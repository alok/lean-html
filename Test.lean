/-
Copyright (c) 2026 Alok Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Html

open Html

/-! ### Minimal Assertion Framework -/

structure TestState where
  passed : Nat := 0
  failed : Nat := 0
  failures : Array String := #[]

abbrev TestM := StateRefT TestState IO

def check (name : String) (cond : Bool) (detail : String := "") : TestM Unit := do
  if cond then
    modify fun s => { s with passed := s.passed + 1 }
  else
    let msg := if detail.isEmpty then s!"FAIL: {name}" else s!"FAIL: {name} — {detail}"
    modify fun s => { s with failed := s.failed + 1, failures := s.failures.push msg }

def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected) s!"expected {repr expected}, got {repr actual}"

def checkOkEq {ε α : Type} [BEq α] [Repr α] [ToString ε] (name : String)
    (actual : Except ε α) (expected : α) : TestM Unit :=
  match actual with
  | .ok v => checkEq name v expected
  | .error e => check name false s!"expected ok {repr expected}, got error: {e}"

def isErr {ε α : Type} : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-! ### 1. Query, Selectors, Link/Heading Extraction & Kernel-Verified IdAllocator -/

def testQueryAndIdAllocator : TestM Unit := do
  let article := elem "article" #[attr "id" "post-1", attr "class" "card featured"] #[
    elem "h1" #[] #[text "Hello World!"],
    elem "p" #[attr "class" "lead"] #[
      text "Visit ",
      elem "a" #[attr "href" "https://alok.blog/", attr "class" "external"] #[text "Alok's Blog"],
      text " and ",
      elem "img" #[attr "src" "/img/logo.png", attr "alt" "Logo", attr "srcset" "/img/a.png 1x, /img/b.png 2x"] #[]
    ],
    elem "section" #[] #[
      elem "h2" #[attr "id" "existing-id"] #[text "Details"],
      elem "ul" #[] #[
        elem "li" #[attr "class" "item active"] #[elem "a" #[attr "href" "/docs"] #[text "Docs"]],
        elem "li" #[attr "class" "item"] #[elem "source" #[attr "src" "/vid.mp4", attr "srcset" "/v1.webp 1x"] #[]]
      ]
    ],
    elem "link" #[attr "rel" "stylesheet", attr "href" "/style.css"] #[],
    elem "script" #[attr "src" "/app.js"] #[]
  ]
  let dom : Array Node := #[article]

  -- Element helpers
  match article with
  | .element el =>
    checkEq "Element.attr? case-insensitive" (el.attr? "ID") (some "post-1")
    checkEq "Element.hasClass" (el.hasClass "featured") true
    checkEq "Element.hasClass missing" (el.hasClass "draft") false
    checkEq "Element.addClass dedup" ((el.addClass "card").classes) #["card", "featured"]
    checkEq "Element.addClass new" ((el.addClass "wide").classes) #["card", "featured", "wide"]
    checkEq "Element.removeAttr" ((el.removeAttr "id").attr? "id") none
  | _ => check "article is element" false

  -- Query combinators
  checkEq "byTag li count" (Query.byTag dom "LI").size 2
  check "byId? existing-id" (Query.byId? dom "existing-id").isSome
  checkEq "byClass item count" (Query.byClass dom "item").size 2
  check "textContent contains title" (hasSubstr (Query.textContent dom) "Hello World!")

  -- CSS selectors (tag, #id, .class, [attr], [attr="val"], compound, descendant, child >, comma)
  match Query.select dom "article#post-1.card > section > ul li.active a[href=\"/docs\"]" with
  | .ok els =>
    checkEq "complex CSS selector match count" els.size 1
    checkEq "complex CSS selector text" els[0]!.textContent "Docs"
  | .error e => check "complex CSS selector" false (toString e)
  match Query.select dom "article > li" with
  | .ok els => checkEq "direct child > rejects grandchild" els.size 0
  | .error e => check "direct child >" false (toString e)
  match Query.select dom "h1, h2" with
  | .ok els => checkEq "comma selector list" els.size 2
  | .error e => check "comma selector list" false (toString e)
  match Query.select dom "a[href]" with
  | .ok els => checkEq "hasAttr selector" els.size 2
  | .error e => check "hasAttr selector" false (toString e)
  check "invalid selector returns error" (isErr (Query.select dom "[unclosed"))
  check "empty selector returns error" (isErr (Query.select dom "   "))

  -- Link & heading extraction
  let links := Query.extractLinks dom
  checkEq "extractLinks count" links.size 9
  checkEq "extractLinks first a" links[0]! { tag := "a", attr := "href", url := "https://alok.blog/", text := "Alok's Blog" }
  check "extractLinks includes srcset" (links.any fun l => l.attr == "srcset" && l.url == "/img/b.png")
  check "extractLinks includes script[src]" (links.any fun l => l.tag == "script" && l.url == "/app.js")
  check "extractLinks includes link[href]" (links.any fun l => l.tag == "link" && l.url == "/style.css")

  let headings := Query.extractHeadings dom
  checkEq "extractHeadings count" headings.size 2
  checkEq "heading 1" headings[0]! { level := 1, id? := none, text := "Hello World!" }
  checkEq "heading 2" headings[1]! { level := 2, id? := some "existing-id", text := "Details" }

  -- Kernel-verified IdAllocator
  checkEq "slugify basic" (IdAllocator.slugify "Hello, World! 2026") "hello-world-2026"
  checkEq "slugify fallback" (IdAllocator.slugify "   !!!   ") "section"
  let (id1, a1) := ({} : IdAllocator).alloc "intro"
  let (id2, a2) := a1.alloc "intro"
  let (id3, a3) := a2.alloc "intro"
  checkEq "alloc 1" id1 "intro"
  checkEq "alloc 2" id2 "intro-1"
  checkEq "alloc 3" id3 "intro-2"
  -- Verify pre-reserved collision avoidance
  let (id4, _) := (a3.reserve "intro-3").alloc "intro"
  checkEq "alloc skips reserved" id4 "intro-4"
  -- Proof witness compiles cleanly in the Lean kernel
  have _ : IdAllocator.firstFree "intro" a3.taken 0 ∉ a3.taken :=
    IdAllocator.firstFree_not_mem "intro" a3.taken 0
  check "firstFree_not_mem kernel proof verified" true

/-! ### 2. Rewrite Tests -/

def testRewrite : TestM Unit := do
  let dom : Array Node := #[
    elem "div" #[] #[
      elem "h1" #[] #[text "Overview"],
      elem "h2" #[] #[text "Overview"],
      elem "h2" #[attr "id" "overview-1"] #[text "Manual"],
      elem "span" #[attr "class" "wrap"] #[elem "a" #[attr "href" "/old"] #[text "Link"]],
      elem "script" #[] #[text "alert(1)"]
    ]
  ]

  -- dropElements
  let dropped := Rewrite.dropElements ["SCRIPT"] dom
  checkEq "dropElements removes script" (Query.byTag dropped "script").size 0

  -- unwrapElements
  let unwrapped := Rewrite.unwrapElements (fun el => el.tag == "span") dropped
  checkEq "unwrapElements removes span" (Query.byTag unwrapped "span").size 0
  checkEq "unwrapElements keeps child a" (Query.byTag unwrapped "a").size 1

  -- rewriteLinks
  let rewritten := Rewrite.rewriteLinks (fun u => "https://alok.blog" ++ u) unwrapped
  checkEq "rewriteLinks updates href"
    ((Query.byTag rewritten "a")[0]!.attr? "href")
    (some "https://alok.blog/old")

  -- injectHeadingIds avoids pre-existing id "overview-1"!
  let (withIds, _) := Rewrite.injectHeadingIds rewritten
  let hs := Query.extractHeadings withIds
  checkEq "injectHeadingIds h1" hs[0]!.id? (some "overview")
  checkEq "injectHeadingIds h2 skips pre-existing overview-1" hs[1]!.id? (some "overview-2")
  checkEq "injectHeadingIds preserves manual id" hs[2]!.id? (some "overview-1")

/-! ### 3. Sanitize Tests (Defense-in-Depth OWASP XSS Suite) -/

def testSanitize : TestM Unit := do
  let pol := Sanitize.defaultPolicy

  -- URL sanitizer checks
  check "isSafeUrl https" (Sanitize.isSafeUrl pol "https://alok.blog/posts")
  check "isSafeUrl mailto" (Sanitize.isSafeUrl pol "mailto:a@b.c")
  check "isSafeUrl relative" (Sanitize.isSafeUrl pol "/docs/index.html")
  check "isSafeUrl blocks javascript:" (!Sanitize.isSafeUrl pol "javascript:alert(1)")
  check "isSafeUrl blocks whitespace/case obfuscated javascript"
    (!Sanitize.isSafeUrl pol "  \tJaVaScRiPt:alert(1)")
  check "isSafeUrl blocks embedded tab javascript"
    (!Sanitize.isSafeUrl pol "java\tscript:alert(1)")
  check "isSafeUrl blocks embedded newline javascript"
    (!Sanitize.isSafeUrl pol "java\nscript:alert(1)")
  check "isSafeUrl blocks NUL javascript"
    (!Sanitize.isSafeUrl pol "\x00javascript:alert(1)")
  check "isSafeUrl blocks vbscript:" (!Sanitize.isSafeUrl pol "vbscript:msgbox(1)")
  check "isSafeUrl blocks data:text/html" (!Sanitize.isSafeUrl pol "data:text/html,<script>alert(1)</script>")
  check "isSafeUrl blocks data:image/svg+xml even with allowDataImages"
    (!Sanitize.isSafeUrl { pol with allowDataImages := true } "data:image/svg+xml,<svg onload=alert(1)>")
  check "isSafeUrl allows data:image/png when allowDataImages"
    (Sanitize.isSafeUrl { pol with allowDataImages := true } "data:image/png;base64,iVBORw0KGgo=")

  -- Sanitize synthetic DOM covering all dangerous OWASP XSS patterns
  let evilNodes : Array Node := #[
    elem "p" #[] #[text "Safe ", elem "b" #[] #[text "bold"]],
    elem "script" #[] #[text "alert(1)"],
    elem "style" #[] #[text "body{background:url(javascript:alert(1))}"],
    elem "iframe" #[attr "srcdoc" "<script>alert(1)</script>"] #[],
    elem "object" #[attr "data" "javascript:alert(1)"] #[],
    elem "embed" #[attr "src" "evil.swf"] #[],
    elem "noscript" #[] #[elem "img" #[attr "src" "x", attr "onerror" "alert(1)"] #[]],
    elem "svg" #[attr "onload" "alert(1)"] #[elem "circle" #[attr "r" "10"] #[] .svg] .svg,
    elem "math" #[] #[elem "mi" #[attr "href" "javascript:alert(1)" (some "xlink")] #[text "x"] .mathml] .mathml,
    elem "img" #[attr "src" "https://alok.blog/a.png", attr "onerror" "alert(1)", attr "alt" "ok"] #[],
    elem "a" #[attr "href" "java\tscript:alert(1)"] #[text "badlink"],
    elem "a" #[attr "href" "https://alok.blog/", attr "target" "_blank", attr "onclick" "evil()"] #[text "goodlink"],
    elem "form" #[attr "action" "javascript:alert(1)"] #[
      elem "button" #[attr "formaction" "javascript:alert(2)"] #[text "go"]
    ],
    elem "details" #[attr "open" "", attr "ontoggle" "alert(1)"] #[elem "summary" #[] #[text "s"]],
    comment "secret comment"
  ]
  let clean := Sanitize.sanitizeNodes pol evilNodes
  let serialized := Emit.emitNodes clean

  check "sanitize strips script" (!hasSubstr serialized "<script")
  check "sanitize strips alert(1)" (!hasSubstr serialized "alert(1)")
  check "sanitize strips style" (!hasSubstr serialized "<style")
  check "sanitize strips iframe/srcdoc" (!hasSubstr serialized "<iframe" && !hasSubstr serialized "srcdoc")
  check "sanitize strips object/embed" (!hasSubstr serialized "<object" && !hasSubstr serialized "<embed")
  check "sanitize strips noscript" (!hasSubstr serialized "<noscript")
  check "sanitize strips foreign svg/math" (!hasSubstr serialized "<svg" && !hasSubstr serialized "<math")
  check "sanitize strips onerror/onclick/ontoggle"
    (!hasSubstr serialized "onerror" && !hasSubstr serialized "onclick" && !hasSubstr serialized "ontoggle")
  check "sanitize strips javascript: URL" (!hasSubstr serialized "javascript:")
  check "sanitize strips form/action/formaction"
    (!hasSubstr serialized "<form" && !hasSubstr serialized "formaction")
  check "sanitize strips comments" (!hasSubstr serialized "<!--")
  check "sanitize keeps safe bold & link"
    (hasSubstr serialized "<p>Safe <b>bold</b></p>" && hasSubstr serialized "href=\"https://alok.blog/\"")
  check "sanitize enforces rel=noopener noreferrer on target=_blank"
    (hasSubstr serialized "rel=\"noopener noreferrer\"")

/-! ### 4. Emit Tests (WHATWG §13.3, html5lib Tree Dump, Tokenizer JSON, Lean.Html Interop) -/

def testEmitAndInterop : TestM Unit := do
  -- WHATWG §13.3 escaping & void / rawtext / template serialization
  checkEq "escapeText" (Emit.escapeText "a & b < c > d\u00A0e") "a &amp; b &lt; c &gt; d&nbsp;e"
  checkEq "escapeAttr" (Emit.escapeAttr "a \"b\" & <c>") "a &quot;b&quot; &amp; &lt;c&gt;"
  checkEq "isVoidElement br" (Emit.isVoidElement "BR") true
  checkEq "isVoidElement div" (Emit.isVoidElement "div") false

  let sampleDoc : Document := {
    quirksMode := .noQuirks
    children := #[
      .doctype { name := some "html" },
      elem "html" #[] #[
        elem "head" #[] #[
          elem "style" #[] #[text "a > b & c"]
        ],
        elem "body" #[] #[
          elem "p" #[attr "class" "x\"y"] #[text "1 < 2", elem "br" #[] #[]],
          .element {
            tag := "template"
            ns := .html
            attrs := #[]
            children := #[]
            templateContent := some #[elem "span" #[] #[text "hi"]]
          },
          comment "ok"
        ]
      ]
    ]
  }
  let htmlOut := Emit.emitDocument sampleDoc
  checkEq "emitDocument §13.3"
    htmlOut
    "<!DOCTYPE html><html><head><style>a > b & c</style></head><body><p class=\"x&quot;y\">1 &lt; 2<br></p><template><span>hi</span></template><!--ok--></body></html>"

  -- html5lib-tests tree dump format (matches parse5 byte-for-byte!)
  let foreignDoc : Document := {
    children := #[
      .doctype { name := some "html", publicId := some "-//W3C//DTD HTML 4.01//EN", systemId := some "http://www.w3.org/TR/html4/strict.dtd" },
      elem "html" #[] #[
        elem "head" #[] #[],
        elem "body" #[] #[
          elem "svg" #[attr "z" "1", attr "a" "2", attr "href" "#x" (some "xlink")] #[
            elem "path" #[attr "d" "M0 0"] #[] .svg
          ] .svg,
          .element {
            tag := "template"
            ns := .html
            attrs := #[]
            children := #[]
            templateContent := some #[text "inside"]
          }
        ]
      ]
    ]
  }
  let expectedDump := String.intercalate "\n" [
    "| <!DOCTYPE html \"-//W3C//DTD HTML 4.01//EN\" \"http://www.w3.org/TR/html4/strict.dtd\">",
    "| <html>",
    "|   <head>",
    "|   <body>",
    "|     <svg svg>",
    "|       a=\"2\"",
    "|       xlink href=\"#x\"",
    "|       z=\"1\"",
    "|       <svg path>",
    "|         d=\"M0 0\"",
    "|     <template>",
    "|       content",
    "|         \"inside\""
  ]
  checkEq "renderHtml5libDocument exact match" (Emit.renderHtml5libDocument foreignDoc) expectedDump

  -- Tokenizer JSON format (coalescing Character tokens + first-wins attrs + DOCTYPE correctness)
  let toks : Array Token := #[
    .doctype { name := some "html", publicId := none, systemId := none, forceQuirks := false },
    .startTag "a" #[attr "href" "first", attr "href" "second"] false,
    .character 'h', .character 'i',
    .startTag "br" #[] true,
    .comment "c",
    .endTag "a",
    .eof
  ]
  checkEq "renderHtml5libTokensJson exact match"
    (Emit.renderHtml5libTokensJson toks)
    "[[\"DOCTYPE\",\"html\",null,null,true],[\"StartTag\",\"a\",{\"href\":\"first\"}],[\"Character\",\"hi\"],[\"StartTag\",\"br\",{},true],[\"Comment\",\"c\"],[\"EndTag\",\"a\"]]"

  -- Zero-dependency bidirectional Lean.Html interop round-trip
  let frag : Array Node := #[
    elem "div" #[attr "id" "box"] #[
      text "hello",
      elem "em" #[] #[text "world"],
      comment "note"
    ]
  ]
  let leanHtml := Emit.nodesToLeanHtml frag
  let back := Emit.ofLeanHtml leanHtml
  checkEq "Lean.Html round-trip" back frag

  -- sanitizeDocument & strictPolicy checks
  let rawDoc : Document := {
    quirksMode := .noQuirks
    children := #[
      .doctype { name := some "html" },
      elem "html" #[] #[
        elem "head" #[] #[elem "script" #[] #[text "evil()"], elem "meta" #[attr "http-equiv" "refresh"] #[]],
        elem "body" #[attr "onload" "evil()"] #[
          elem "p" #[] #[text "Hello ", elem "img" #[attr "src" "/a.png", attr "alt" "pic"] #[]]
        ]
      ]
    ]
  }
  let cleanDoc := Sanitize.sanitizeDocument Sanitize.defaultPolicy rawDoc
  let cleanHtml := Emit.emitDocument cleanDoc
  check "sanitizeDocument keeps doctype & p"
    (hasSubstr cleanHtml "<!DOCTYPE html>" && hasSubstr cleanHtml "<p>Hello ")
  check "sanitizeDocument strips head script/meta and body onload"
    (!hasSubstr cleanHtml "<script" && !hasSubstr cleanHtml "<meta" && !hasSubstr cleanHtml "onload")
  let strictClean := Emit.emitNodes (Sanitize.sanitizeNodes Sanitize.strictPolicy #[
    elem "p" #[] #[elem "a" #[attr "href" "/rel"] #[text "rel"], elem "img" #[attr "src" "https://x.com/a.png"] #[]]
  ])
  check "strictPolicy blocks relative href and img"
    (!hasSubstr strictClean "href=" && !hasSubstr strictClean "<img")

  -- Error & FragmentContext foundation checks
  checkEq "FragmentContext.parse? html" (FragmentContext.parse? "div") (some { tag := "div", ns := .html })
  checkEq "FragmentContext.parse? svg" (FragmentContext.parse? "svg g") (some { tag := "g", ns := .svg })
  checkEq "FragmentContext.parse? math" (FragmentContext.parse? "math mi") (some { tag := "mi", ns := .mathml })
  checkEq "FragmentContext.parse? empty" (FragmentContext.parse? "   ") none
  let err := HtmlError.mkAt .limit { line := 1, col := 3 } "limit hit"
  check "HtmlError.pretty" (hasSubstr (err.pretty (some "<a></a>") (some "in.html")) "in.html:1:3")

  -- Regression tests for verifier #57 findings:
  -- 1. SVG/MathML + HTML integration point Lean.Html round-trip & merged raw comments
  let svgNode := elem "svg" #[attr "viewBox" "0 0 10 10"] #[
    elem "a" #[attr "href" "#x" (some "xlink")] #[
      elem "circle" #[attr "r" "5"] #[] .svg
    ] .svg,
    elem "foreignObject" #[] #[
      elem "p" #[attr "class" "in-fo"] #[text "hi"]
    ] .svg
  ] .svg
  checkEq "Lean.Html SVG + foreignObject round-trip"
    (Emit.ofLeanHtml (Emit.nodeToLeanHtml svgNode)) #[svgNode]
  let mathNode := elem "math" #[] #[
    elem "mi" #[attr "lang" "en" (some "xml")] #[text "x"] .mathml
  ] .mathml
  checkEq "Lean.Html MathML round-trip"
    (Emit.ofLeanHtml (Emit.nodeToLeanHtml mathNode)) #[mathNode]
  checkEq "ofLeanHtml rejects merged raw comments"
    (Emit.ofLeanHtml (.raw "<!--a--><!--b-->")) #[.text "<!--a--><!--b-->"]

  -- 2. Sanitize: comment breakout (stripComments := false), DOCTYPE breakout, srcset/ping, rel tokens
  let keepCommentsPol := { Sanitize.defaultPolicy with stripComments := false }
  for badCmt in ["><script>alert(1)</script>", "-><script>alert(1)</script>",
                 "--><script>alert(1)</script>", "--!><script>alert(1)</script>"] do
    let out := Emit.emitNodes (Sanitize.sanitizeNodes keepCommentsPol #[comment badCmt])
    check s!"comment breakout neutralized ({badCmt.take 4})"
      (out.startsWith "<!--" && out.endsWith "-->" && !hasSubstr out "<script>") out
  let evilDoctypeDoc : Document := {
    children := #[
      .doctype { name := some "html><script>alert(1)</script>" },
      elem "html" #[] #[elem "head" #[] #[], elem "body" #[] #[elem "p" #[] #[text "ok"]]]
    ]
  }
  let cleanDtHtml := Emit.emitDocument (Sanitize.sanitizeDocument Sanitize.defaultPolicy evilDoctypeDoc)
  check "DOCTYPE breakout neutralized"
    (cleanDtHtml.startsWith "<!DOCTYPE html>" && !hasSubstr cleanDtHtml "<script>") cleanDtHtml
  let customUrlPol : SanitizePolicy := {
    Sanitize.defaultPolicy with
    tagAttrs := Sanitize.defaultPolicy.tagAttrs ++ #[
      ("img", #["src", "srcset", "alt"]),
      ("a", #["href", "rel", "target", "ping"])
    ]
  }
  let customClean := Emit.emitNodes (Sanitize.sanitizeNodes customUrlPol #[
    elem "img" #[attr "srcset" "javascript:alert(1) 1x, https://cdn.example.com/w_400,q_auto/a.jpg 2x"] #[],
    elem "a" #[attr "href" "https://alok.blog/", attr "ping" "javascript:alert(1)\thttps://alok.blog/ping", attr "target" "_blank", attr "rel" "nofollow\tnoopener"] #[text "p"],
    elem "a" #[attr "href" "https://alok.blog/", attr "target" "_blank", attr "rel" "opener"] #[text "o"]
  ])
  check "custom srcset filters javascript: and keeps comma CDN URL"
    (!hasSubstr customClean "javascript:" && hasSubstr customClean "https://cdn.example.com/w_400,q_auto/a.jpg 2x")
    customClean
  check "custom ping filters javascript: and keeps https"
    (hasSubstr customClean "ping=\"https://alok.blog/ping\"") customClean
  check "rel handles tab whitespace without duplicating noopener"
    (hasSubstr customClean "rel=\"nofollow noopener noreferrer\"") customClean
  check "rel strips opener when enforceNoOpener"
    (hasSubstr customClean "rel=\"noopener noreferrer\"" && !hasSubstr customClean "rel=\"opener") customClean

  -- 3. WHATWG §4.8.4.2.1 srcset parsing & CSS selector non-ASCII / empty unquoted attr
  let cdnSrcset := "https://cdn.example.com/w_400,q_auto/pic.jpg 400w, https://cdn.example.com/w_800,q_auto/pic.jpg 800w"
  let dataSrcset := "data:image/png;base64,iVBORw0KGgo= 1x, https://example.com/a.png 2x"
  let srcsetLinks := Query.extractLinks #[
    elem "img" #[attr "srcset" cdnSrcset] #[],
    elem "source" #[attr "srcset" dataSrcset] #[]
  ]
  checkEq "WHATWG srcset comma URL count" srcsetLinks.size 4
  checkEq "WHATWG srcset CDN url 1" srcsetLinks[0]!.url "https://cdn.example.com/w_400,q_auto/pic.jpg"
  checkEq "WHATWG srcset CDN url 2" srcsetLinks[1]!.url "https://cdn.example.com/w_800,q_auto/pic.jpg"
  checkEq "WHATWG srcset data URI" srcsetLinks[2]!.url "data:image/png;base64,iVBORw0KGgo="
  checkEq "WHATWG srcset after data URI" srcsetLinks[3]!.url "https://example.com/a.png"
  let uniDom : Array Node := #[elem "div" #[attr "id" "café", attr "class" "日本語", attr "data-empty" ""] #[]]
  match Query.select uniDom "#café.日本語[data-empty=\"\"]" with
  | .ok els => checkEq "CSS selector non-ASCII id/class + empty quoted attr" els.size 1
  | .error e => check "CSS selector non-ASCII" false (toString e)
  check "CSS selector rejects empty unquoted [attr=]" (isErr (Query.select uniDom "[data-empty=]"))

/-! ### 5. End-to-End Integrated Parser + Query + Rewrite + Sanitize + Emit + DoS Tests -/

def testEndToEnd : TestM Unit := do
  -- 1. Real Html.parse: entities, Windows-1252, adoption agency, foster parenting, template, SVG/MathML
  let docHtml :=
    "<!DOCTYPE html><html><head><title>A &amp; B &#x80; &mdash;</title></head><body>" ++
    "<p><b>1<i>2</b>3</i></p>" ++
    "<table>foster<tr><td>cell</td></tr></table>" ++
    "<template><span>inside</span></template>" ++
    "<svg viewbox=\"0 0 10 10\"><lineargradient></lineargradient><a xlink:href=\"#x\"><circle r=\"4\"/></a></svg>" ++
    "<math><mi definitionurl=\"https://example.com\">x</mi></math>" ++
    "</body></html>"
  match Html.parse docHtml with
  | .error e => check "e2e Html.parse docHtml" false (toString e)
  | .ok doc =>
    let tree := Emit.renderHtml5libDocument doc
    check "e2e Windows-1252 € and &mdash; decoded"
      (hasSubstr tree "A & B € —") tree
    check "e2e adoption agency splits <i> across <b>"
      (hasSubstr tree "|       <b>\n|         \"1\"\n|         <i>\n|           \"2\"\n|       <i>\n|         \"3\"") tree
    check "e2e foster parenting moves text before <table>"
      (hasSubstr tree "|     \"foster\"\n|     <table>") tree
    check "e2e <template> puts child in templateContent"
      (hasSubstr tree "|     <template>\n|       content\n|         <span>") tree
    check "e2e SVG camelCase tag/attr + xlink namespace"
      (hasSubstr tree "viewBox=\"0 0 10 10\"" && hasSubstr tree "<svg linearGradient>" && hasSubstr tree "xlink href=\"#x\"") tree
    check "e2e MathML definitionURL adjusted"
      (hasSubstr tree "definitionURL=\"https://example.com\"") tree
    -- Lean.Html round-trip on real parsed SVG + MathML nodes
    let svgs := Query.byTag doc.children "svg"
    checkEq "e2e found parsed svg" svgs.size 1
    if h : 0 < svgs.size then
      let svgNode := Node.element svgs[0]
      checkEq "e2e Lean.Html round-trip on parsed SVG"
        (Emit.ofLeanHtml (Emit.nodeToLeanHtml svgNode)) #[svgNode]

  -- 2. Real Html.tokenize
  match Html.tokenize "<a href='1'>hi&amp;</a>" with
  | .ok toks =>
    checkEq "e2e tokenize JSON"
      (Emit.renderHtml5libTokensJson toks)
      "[[\"StartTag\",\"a\",{\"href\":\"1\"}],[\"Character\",\"hi&\"],[\"EndTag\",\"a\"]]"
  | .error e => check "e2e tokenize" false (toString e)

  -- 3. End-to-end parse -> sanitize -> emit -> re-parse on raw OWASP XSS vectors
  let rawXssVectors : List (String × String) := [
    ("script", "<p>hi</p><script>alert(1)</script>"),
    ("mixed-script", "<ScRiPt>alert(1)</ScRiPt>"),
    ("nested-script", "<scr<script>ipt>alert(1)</scr</script>ipt>"),
    ("img-onerror", "<img src=\"x\" onerror=\"alert(1)\">"),
    ("svg-onload", "<svg onload=\"alert(1)\"><circle r=\"10\"/></svg>"),
    ("js-tab-entity", "<a href=\"java&#x09;script:alert(1)\">click</a>"),
    ("js-dec-entity", "<a href=\"&#106;&#97;vascript:alert(1)\">click</a>"),
    ("vbscript", "<a href=\"vbscript:msgbox(1)\">click</a>"),
    ("data-html", "<a href=\"data:text/html,<script>alert(1)</script>\">click</a>"),
    ("iframe-srcdoc", "<iframe srcdoc=\"<script>alert(1)</script>\"></iframe>"),
    ("object-embed", "<object data=\"javascript:alert(1)\"></object><embed src=\"evil.swf\">"),
    ("style", "<style>body{background:url(\"javascript:alert(1)\")}</style><p>safe</p>"),
    ("math-xlink", "<math><mi xlink:href=\"javascript:alert(1)\">x</mi></math>"),
    ("form-action", "<form action=\"javascript:alert(1)\"><button formaction=\"javascript:alert(2)\">go</button></form>"),
    ("details-ontoggle", "<details open ontoggle=\"alert(1)\"><summary>s</summary></details>"),
    ("noscript-mxss", "<noscript><p title=\"</noscript><img src=x onerror=alert(1)>\"></noscript>")
  ]
  for (name, raw) in rawXssVectors do
    match Html.sanitize raw with
    | .error e => check s!"e2e sanitize {name}" false (toString e)
    | .ok cleanHtml =>
      match Html.parseFragment cleanHtml with
      | .error e => check s!"e2e re-parse sanitized {name}" false (toString e)
      | .ok reparsed =>
        let badTags := Query.findAll reparsed fun el =>
          el.ns != .html || ["script", "style", "iframe", "object", "embed", "form", "noscript"].contains el.tag
        let badAttrs := Query.findAll reparsed fun el =>
          el.attrs.any fun a =>
            a.name.startsWith "on" || a.name == "srcdoc" ||
            hasSubstr (a.value.toLower) "javascript:" || hasSubstr (a.value.toLower) "vbscript:"
        check s!"e2e XSS neutralized after re-parse ({name})"
          (badTags.isEmpty && badAttrs.isEmpty)
          s!"clean={cleanHtml}"
  match Html.sanitize "<p>Safe <b>bold</b> and <a href=\"https://alok.blog/\" target=\"_blank\">Alok</a></p>" with
  | .ok clean =>
    check "e2e sanitize preserves safe blog HTML + rel=noopener noreferrer"
      (hasSubstr clean "<b>bold</b>" && hasSubstr clean "https://alok.blog/" && hasSubstr clean "noopener noreferrer")
      clean
  | .error e => check "e2e sanitize safe blog HTML" false (toString e)

  -- 4. Realistic blog article: parse -> injectHeadingIds -> rewriteLinks -> extractLinks + CSS select
  let blogHtml :=
    "<article><h1>Intro</h1><h2>Intro</h2>" ++
    "<p>Read <a class=\"ext\" href=\"/posts/lean\">Lean</a></p>" ++
    "<img srcset=\"https://cdn.example.com/w_400,q_auto/fig.png 400w, https://cdn.example.com/w_800,q_auto/fig.png 800w\">" ++
    "<svg viewBox=\"0 0 20 20\"><path d=\"M0 0\"/></svg><math><mi>x</mi></math></article>"
  match Html.parseFragment blogHtml with
  | .error e => check "e2e parse blogHtml" false (toString e)
  | .ok frag =>
    let (withIds, _) := Rewrite.injectHeadingIds frag
    let rewritten := Rewrite.rewriteLinks (fun u => if u.startsWith "/" then "https://alok.blog" ++ u else u) withIds
    let hs := Query.extractHeadings rewritten
    checkEq "e2e blog heading 1 id" hs[0]!.id? (some "intro")
    checkEq "e2e blog heading 2 unique id" hs[1]!.id? (some "intro-1")
    let links := Query.extractLinks rewritten
    checkEq "e2e blog rewritten link" links[0]!.url "https://alok.blog/posts/lean"
    checkEq "e2e blog srcset url 1" links[1]!.url "https://cdn.example.com/w_400,q_auto/fig.png"
    checkEq "e2e blog srcset url 2" links[2]!.url "https://cdn.example.com/w_800,q_auto/fig.png"
    match Query.select rewritten "article > p a.ext" with
    | .ok matched => checkEq "e2e blog CSS select" matched.size 1
    | .error e => check "e2e blog CSS select" false (toString e)

  -- 5. End-to-end DoS limits & invalid UTF-8 handling
  let unclosed10k := String.join (List.replicate 10000 "<div>")
  match Html.parse unclosed10k with
  | .error e => checkEq "e2e 10k unclosed <div> returns .limit" e.kind .limit
  | .ok _ => check "e2e 10k unclosed <div> blocked" false

  let aaaBomb := String.join (List.replicate 150 "<b><i><u>") ++ "x" ++ String.join (List.replicate 150 "</b></i></u>")
  check "e2e adoption-agency bomb handled safely" (Html.parse aaaBomb).isOk

  let deepTable := String.join (List.replicate 500 "<table><tr><td>") ++ "x"
  match Html.parse deepTable with
  | .error e => checkEq "e2e 500-deep <table> returns .limit" e.kind .limit
  | .ok _ => check "e2e 500-deep <table> blocked" false

  let manyAttrs := "<div " ++ String.join ((List.range 2000).map fun i => s!"a{i}=\"1\" ") ++ "></div>"
  match Html.parse manyAttrs with
  | .error e => checkEq "e2e 2000 attrs returns .limit" e.kind .limit
  | .ok _ => check "e2e 2000 attrs blocked" false

  match Html.parseBytes (ByteArray.mk #[0x3C, 0x70, 0x3E, 0xFF, 0x3C, 0x2F, 0x70, 0x3E]) with
  | .ok doc => check "e2e invalid UTF-8 replaced with U+FFFD" (hasSubstr (Query.textContent doc.children) "\uFFFD")
  | .error e => check "e2e invalid UTF-8 handled" false (toString e)

  -- 6. Two WHATWG edge cases where lean-html strictly conforms (and beats parse5 8.1.1!):
  -- (a) WHATWG §13.2.5.42: CDATA section inside MathML text integration point <mo>
  match Html.parse "<math><mo><![CDATA[abc]]></mo></math>" with
  | .ok doc =>
    let tree := Emit.renderHtml5libDocument doc
    check "e2e WHATWG MathML <mo> CDATA parses as text"
      (hasSubstr tree "|       <math mo>\n|         \"abc\"") tree
  | .error e => check "e2e WHATWG MathML CDATA" false (toString e)

  -- (b) WHATWG §13.4 Step 4: <noscript> fragment with scriptingEnabled := false parses HTML markup
  match Html.parseFragment "<p>hi</p>" { tag := "noscript", ns := .html } { scriptingEnabled := false } with
  | .ok nodes =>
    checkEq "e2e WHATWG noscript fragment (script-off) parses <p>"
      (Emit.renderHtml5libFragment nodes) "| <p>\n|   \"hi\""
  | .error e => check "e2e WHATWG noscript fragment" false (toString e)

def main : IO UInt32 := do
  let (_, st) ← (do
    testQueryAndIdAllocator
    testRewrite
    testSanitize
    testEmitAndInterop
    testEndToEnd
  ).run {}
  for f in st.failures do
    IO.eprintln f
  IO.println s!"htmlTest: {st.passed} passed, {st.failed} failed"
  return if st.failed == 0 then 0 else 1
