/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Html

namespace Html.CLI

private def usage : String :=
  String.intercalate "\n" [
    "Usage: html-cli <command> [options] [file]",
    "",
    "Single-input commands (reads from [file] or raw stdin):",
    "  tree [--script-on] [file]                         Emit html5lib-tests tree dump",
    "  fragment --context <ctx> [--script-on] [file]     Parse fragment and emit tree dump",
    "  tokens [--state <s>] [--last-start-tag <t>] [f]   Emit html5lib-tests tokenizer JSON",
    "  emit [file]                                       Parse and serialize via WHATWG §13.3",
    "  sanitize [--fragment] [file]                      Parse, XSS-sanitize, and serialize",
    "  links [file]                                      Extract links as compact JSON array",
    "",
    "Batch commands (manifest TSV, exact UTF-8 byte framing ===CASE <id> OK|ERR <bytes>):",
    "  batch-tree [--script-on] <manifest.tsv>           <id>\\t<path>[\\tscript-on|script-off]",
    "  batch-fragment [--script-on] <manifest.tsv>       <id>\\t<ctx>\\t<path>[\\tscript-on|script-off]",
    "  batch-tokens <manifest.tsv>                       <id>\\t<path> or <id>\\t<state>\\t<lastTag>\\t<path>",
    "  batch-sanitize [--fragment] <manifest.tsv>        <id>\\t<path>"
  ] ++ "\n"

private def asciiLower (s : String) : String :=
  s.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private partial def readStdinBytes : IO ByteArray := do
  let stdin ← IO.getStdin
  let mut acc := ByteArray.empty
  repeat do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then break
    acc := acc ++ chunk
  return acc

private def readInputBytes (file? : Option String) : IO (Except String ByteArray) := do
  match file? with
  | some path =>
    try
      return .ok (← IO.FS.readBinFile path)
    catch e =>
      return .error s!"failed to read file '{path}': {e}"
  | none =>
    try
      return .ok (← readStdinBytes)
    catch e =>
      return .error s!"failed to read stdin: {e}"

private def writeStdoutStr (s : String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.write s.toUTF8
  stdout.flush

private def writeStderrLine (s : String) : IO Unit := do
  let stderr ← IO.getStderr
  stderr.write (s ++ "\n").toUTF8
  stderr.flush

private def writeBatchCase (stdout : IO.FS.Stream) (cid : String) (ok : Bool)
    (payload : String) : IO Unit := do
  let payloadBytes := payload.toUTF8
  let status := if ok then "OK" else "ERR"
  let header := s!"===CASE {cid} {status} {payloadBytes.size}\n"
  stdout.write header.toUTF8
  stdout.write payloadBytes
  stdout.write "\n".toUTF8

private def parseState? (s : String) : Option TokenizerState :=
  match asciiLower s.trimAscii.copy with
  | "data" | "data state" => some .data
  | "rcdata" | "rcdata state" => some .rcdata
  | "rawtext" | "rawtext state" => some .rawtext
  | "script-data" | "scriptdata" | "script data state" => some .scriptData
  | "plaintext" | "plaintext state" => some .plaintext
  | "cdata" | "cdatasection" | "cdata section state" => some .cdataSection
  | _ => none

private def parseScriptOverride (tok : String) (default : Bool) : Bool :=
  match asciiLower tok.trimAscii.copy with
  | "script-on" | "true" | "1" | "on" => true
  | "script-off" | "false" | "0" | "off" => false
  | _ => default

private def renderTreeWithNl (s : String) : String :=
  if s.isEmpty then "" else s ++ "\n"

private def formatLinksJson (links : Array ExtractedLink) : String :=
  let arr := links.map fun l =>
    Lean.Json.mkObj [
      ("tag", .str l.tag),
      ("attr", .str l.attr),
      ("url", .str l.url),
      ("text", .str l.text)
    ]
  (Lean.Json.arr arr).compress ++ "\n"

private def runSingle (file? : Option String)
    (handler : ByteArray → Except HtmlError String) : IO UInt32 := do
  match ← readInputBytes file? with
  | .error ioErr =>
    writeStderrLine s!"error: {ioErr}"
    return 1
  | .ok bytes =>
    match handler bytes with
    | .ok out =>
      writeStdoutStr out
      return 0
    | .error err =>
      writeStderrLine (toString err)
      return 1

private def stripTrailingCr (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).copy else s

private def runBatchLines (manifestPath : String)
    (handleCols : List String → IO (Option (String × Except String String))) : IO UInt32 := do
  let content ←
    try
      IO.FS.readFile manifestPath
    catch e =>
      writeStderrLine s!"error: failed to read manifest '{manifestPath}': {e}"
      return 1
  let stdout ← IO.getStdout
  for rawLine in content.splitOn "\n" do
    let line := stripTrailingCr rawLine
    if !line.trimAscii.isEmpty then
      let cols := line.splitOn "\t"
      match ← handleCols cols with
      | none => pure ()
      | some (cid, .ok payload) => writeBatchCase stdout cid true payload
      | some (cid, .error errMsg) => writeBatchCase stdout cid false errMsg
  stdout.flush
  return 0

private def parseTreeArgs (args : List String) : Except String (Bool × Option String) := do
  let mut scriptOn := false
  let mut file? : Option String := none
  for arg in args do
    if arg == "--script-on" then
      scriptOn := true
    else if arg == "--script-off" then
      scriptOn := false
    else if arg.startsWith "-" then
      throw s!"unknown option '{arg}'"
    else if file?.isNone then
      file? := some arg
    else
      throw s!"unexpected extra argument '{arg}'"
  return (scriptOn, file?)

private def parseFragmentArgs (args : List String) :
    Except String (Option String × Bool × Option String) := do
  let mut ctx? : Option String := none
  let mut scriptOn := false
  let mut file? : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--context" :: val :: tl =>
      ctx? := some val
      rest := tl
    | ["--context"] =>
      throw "missing value for --context"
    | "--script-on" :: tl =>
      scriptOn := true
      rest := tl
    | "--script-off" :: tl =>
      scriptOn := false
      rest := tl
    | arg :: tl =>
      if arg.startsWith "-" then
        throw s!"unknown option '{arg}'"
      else if file?.isNone then
        file? := some arg
        rest := tl
      else
        throw s!"unexpected extra argument '{arg}'"
    | [] => break
  return (ctx?, scriptOn, file?)

private def parseTokensArgs (args : List String) :
    Except String (TokenizerState × Option String × Option String) := do
  let mut state : TokenizerState := .data
  let mut lastTag? : Option String := none
  let mut file? : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--state" :: val :: tl =>
      match parseState? val with
      | some st => state := st
      | none => throw s!"unknown tokenizer state '{val}'"
      rest := tl
    | ["--state"] => throw "missing value for --state"
    | "--last-start-tag" :: val :: tl =>
      lastTag? := if val.isEmpty then none else some val
      rest := tl
    | ["--last-start-tag"] => throw "missing value for --last-start-tag"
    | arg :: tl =>
      if arg.startsWith "-" then
        throw s!"unknown option '{arg}'"
      else if file?.isNone then
        file? := some arg
        rest := tl
      else
        throw s!"unexpected extra argument '{arg}'"
    | [] => break
  return (state, lastTag?, file?)

private def parseSanitizeArgs (args : List String) : Except String (Bool × Option String) := do
  let mut isFrag := false
  let mut file? : Option String := none
  for arg in args do
    if arg == "--fragment" then
      isFrag := true
    else if arg.startsWith "-" then
      throw s!"unknown option '{arg}'"
    else if file?.isNone then
      file? := some arg
    else
      throw s!"unexpected extra argument '{arg}'"
  return (isFrag, file?)

private def parseSingleFileArg (args : List String) : Except String (Option String) :=
  match args with
  | [] => .ok none
  | [f] =>
    if f.startsWith "-" then .error s!"unknown option '{f}'"
    else .ok (some f)
  | _ => .error "expected at most one file path argument"

private def liftHtmlErr {α : Type} : Except HtmlError α → Except String α
  | .ok v => .ok v
  | .error e => .error (toString e)

/-- Main CLI entrypoint invoked by `Main.lean`. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [] | ["--help"] | ["-h"] | ["help"] =>
    writeStdoutStr usage
    return 0

  | "tree" :: rest =>
    match parseTreeArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (scriptOn, file?) =>
      runSingle file? fun bytes =>
        (TreeBuilder.parseDocumentBytes bytes { scriptingEnabled := scriptOn }).map
          (fun doc => renderTreeWithNl (Emit.renderHtml5libDocument doc))

  | "fragment" :: rest =>
    match parseFragmentArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (none, _, _) =>
      writeStderrLine "error: fragment requires --context <ctx>"
      return 2
    | .ok (some ctxStr, scriptOn, file?) =>
      match FragmentContext.parse? ctxStr with
      | none =>
        writeStderrLine (toString (HtmlError.mkAt .invalidFragment {} s!"invalid fragment context '{ctxStr}'"))
        return 1
      | some ctx =>
        runSingle file? fun bytes =>
          (TreeBuilder.parseFragmentBytes bytes ctx { scriptingEnabled := scriptOn }).map
            (fun nodes => renderTreeWithNl (Emit.renderHtml5libFragment nodes))

  | "tokens" :: rest =>
    match parseTokensArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (state, lastTag?, file?) =>
      runSingle file? fun bytes =>
        (Tokenizer.tokenizeBytes bytes state lastTag?).map
          (fun toks => Emit.renderHtml5libTokensJson toks ++ "\n")

  | "emit" :: rest =>
    match parseSingleFileArg rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok file? =>
      runSingle file? fun bytes =>
        (TreeBuilder.parseDocumentBytes bytes).map Emit.emitDocument

  | "sanitize" :: rest =>
    match parseSanitizeArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (isFrag, file?) =>
      runSingle file? fun bytes =>
        if isFrag then
          Sanitize.sanitizeFragmentBytes bytes
        else
          (TreeBuilder.parseDocumentBytes bytes).map fun doc =>
            Emit.emitDocument (Sanitize.sanitizeDocument Sanitize.defaultPolicy doc)

  | "links" :: rest =>
    match parseSingleFileArg rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok file? =>
      runSingle file? fun bytes =>
        (TreeBuilder.parseDocumentBytes bytes).map fun doc =>
          formatLinksJson (Query.extractLinks doc.children)

  | "batch-tree" :: rest =>
    match parseTreeArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (_, none) =>
      writeStderrLine "error: batch-tree requires <manifest.tsv>"
      return 2
    | .ok (defaultScript, some manifest) =>
      runBatchLines manifest fun cols => do
        match cols with
        | [cid, fpath] =>
          match ← readInputBytes (some fpath) with
          | .error e => return some (cid, .error e)
          | .ok bytes =>
            let res := (TreeBuilder.parseDocumentBytes bytes { scriptingEnabled := defaultScript }).map
              (fun doc => renderTreeWithNl (Emit.renderHtml5libDocument doc))
            return some (cid, liftHtmlErr res)
        | cid :: fpath :: modeStr :: _ =>
          let scriptOn := parseScriptOverride modeStr defaultScript
          match ← readInputBytes (some fpath) with
          | .error e => return some (cid, .error e)
          | .ok bytes =>
            let res := (TreeBuilder.parseDocumentBytes bytes { scriptingEnabled := scriptOn }).map
              (fun doc => renderTreeWithNl (Emit.renderHtml5libDocument doc))
            return some (cid, liftHtmlErr res)
        | _ => return none

  | "batch-fragment" :: rest =>
    match parseTreeArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (_, none) =>
      writeStderrLine "error: batch-fragment requires <manifest.tsv>"
      return 2
    | .ok (defaultScript, some manifest) =>
      runBatchLines manifest fun cols => do
        match cols with
        | [cid, ctxStr, fpath] =>
          match FragmentContext.parse? ctxStr with
          | none => return some (cid, .error s!"invalid fragment context '{ctxStr}'")
          | some ctx =>
            match ← readInputBytes (some fpath) with
            | .error e => return some (cid, .error e)
            | .ok bytes =>
              let res := (TreeBuilder.parseFragmentBytes bytes ctx { scriptingEnabled := defaultScript }).map
                (fun nodes => renderTreeWithNl (Emit.renderHtml5libFragment nodes))
              return some (cid, liftHtmlErr res)
        | cid :: ctxStr :: fpath :: modeStr :: _ =>
          let scriptOn := parseScriptOverride modeStr defaultScript
          match FragmentContext.parse? ctxStr with
          | none => return some (cid, .error s!"invalid fragment context '{ctxStr}'")
          | some ctx =>
            match ← readInputBytes (some fpath) with
            | .error e => return some (cid, .error e)
            | .ok bytes =>
              let res := (TreeBuilder.parseFragmentBytes bytes ctx { scriptingEnabled := scriptOn }).map
                (fun nodes => renderTreeWithNl (Emit.renderHtml5libFragment nodes))
              return some (cid, liftHtmlErr res)
        | _ => return none

  | "batch-tokens" :: [manifest] =>
    runBatchLines manifest fun cols => do
      match cols with
      | [cid, fpath] =>
        match ← readInputBytes (some fpath) with
        | .error e => return some (cid, .error e)
        | .ok bytes =>
          let res := (Tokenizer.tokenizeBytes bytes .data none).map
            (fun toks => Emit.renderHtml5libTokensJson toks ++ "\n")
          return some (cid, liftHtmlErr res)
      | cid :: stateStr :: lastTagStr :: fpath :: _ =>
        match parseState? stateStr with
        | none => return some (cid, .error s!"unknown tokenizer state '{stateStr}'")
        | some st =>
          let lastTag? := if lastTagStr.isEmpty then none else some lastTagStr
          match ← readInputBytes (some fpath) with
          | .error e => return some (cid, .error e)
          | .ok bytes =>
            let res := (Tokenizer.tokenizeBytes bytes st lastTag?).map
              (fun toks => Emit.renderHtml5libTokensJson toks ++ "\n")
            return some (cid, liftHtmlErr res)
      | _ => return none

  | "batch-sanitize" :: rest =>
    match parseSanitizeArgs rest with
    | .error msg => writeStderrLine s!"error: {msg}"; return 2
    | .ok (_, none) =>
      writeStderrLine "error: batch-sanitize requires <manifest.tsv>"
      return 2
    | .ok (isFrag, some manifest) =>
      runBatchLines manifest fun cols => do
        match cols with
        | cid :: fpath :: _ =>
          match ← readInputBytes (some fpath) with
          | .error e => return some (cid, .error e)
          | .ok bytes =>
            let res :=
              if isFrag then
                Sanitize.sanitizeFragmentBytes bytes
              else
                (TreeBuilder.parseDocumentBytes bytes).map fun doc =>
                  Emit.emitDocument (Sanitize.sanitizeDocument Sanitize.defaultPolicy doc)
            return some (cid, liftHtmlErr res)
        | _ => return none

  | cmd :: _ =>
    writeStderrLine s!"error: unknown command '{cmd}'\n{usage}"
    return 2

end Html.CLI
