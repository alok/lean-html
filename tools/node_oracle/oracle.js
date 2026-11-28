#!/usr/bin/env node
"use strict";

/**
 * Node WHATWG HTML5 oracle wrapper around `parse5` 8.1.1.
 *
 * Modes:
 *   node oracle.js batch-tree       # stdin JSONL {"id", "html", "fragment"?, "scripting"?}
 *                                   # stdout JSONL {"id", "ok", "tree", "error"}
 *   node oracle.js batch-tokens     # stdin JSONL {"id", "html", "state"?, "lastStartTag"?}
 *                                   # stdout JSONL {"id", "ok", "tokens", "error"}
 *   node oracle.js batch-audit-xss  # stdin JSONL {"id", "html"}
 *                                   # stdout JSONL {"id", "safe", "violations", "hasSafeContent"}
 *   node oracle.js batch-serialize  # stdin JSONL {"id", "html", "fragment"?}
 *                                   # stdout JSONL {"id", "ok", "html", "error"}
 */

const readline = require("readline");
const parse5 = require("parse5");

const NS_HTML = "http://www.w3.org/1999/xhtml";
const NS_SVG = "http://www.w3.org/2000/svg";
const NS_MATHML = "http://www.w3.org/1998/Math/MathML";

function formatTagName(node) {
  if (node.namespaceURI === NS_SVG) return `svg ${node.tagName}`;
  if (node.namespaceURI === NS_MATHML) return `math ${node.tagName}`;
  return node.tagName;
}

function formatAttrName(attr) {
  if (attr.prefix) return `${attr.prefix} ${attr.name}`;
  return attr.name;
}

function serializeTree(doc) {
  const lines = [];

  function walk(node, depth) {
    const indent = "| " + "  ".repeat(depth);
    if (node.nodeName === "#document" || node.nodeName === "#document-fragment") {
      for (const ch of node.childNodes || []) {
        walk(ch, depth);
      }
      return;
    }
    if (node.nodeName === "#documentType") {
      const name = node.name || "";
      const pub = node.publicId || "";
      const sys = node.systemId || "";
      if (pub || sys) {
        lines.push(`${indent}<!DOCTYPE ${name} "${pub}" "${sys}">`);
      } else {
        lines.push(`${indent}<!DOCTYPE ${name}>`);
      }
      return;
    }
    if (node.nodeName === "#comment") {
      lines.push(`${indent}<!-- ${node.data} -->`);
      return;
    }
    if (node.nodeName === "#text") {
      lines.push(`${indent}"${node.value}"`);
      return;
    }
    lines.push(`${indent}<${formatTagName(node)}>`);
    const attrs = (node.attrs || []).map((a) => [formatAttrName(a), a.value]);
    attrs.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    const attrIndent = "| " + "  ".repeat(depth + 1);
    for (const [k, v] of attrs) {
      lines.push(`${attrIndent}${k}="${v}"`);
    }
    if (node.tagName === "template" && node.namespaceURI === NS_HTML && node.content) {
      lines.push(`${attrIndent}content`);
      for (const ch of node.content.childNodes || []) {
        walk(ch, depth + 2);
      }
    }
    for (const ch of node.childNodes || []) {
      walk(ch, depth + 1);
    }
  }

  walk(doc, 0);
  return lines.join("\n");
}

function makeFragmentContext(spec) {
  const parts = spec.trim().split(/\s+/);
  let ns = NS_HTML;
  let tag = parts[0];
  if (parts.length >= 2) {
    if (parts[0] === "svg") {
      ns = NS_SVG;
      tag = parts[1];
    } else if (parts[0] === "math") {
      ns = NS_MATHML;
      tag = parts[1];
    }
  }
  return parse5.defaultTreeAdapter.createElement(tag, ns, []);
}

function runTree(req) {
  try {
    const opts = { scriptingEnabled: req.scripting !== false };
    const doc = req.fragment
      ? parse5.parseFragment(makeFragmentContext(req.fragment), req.html, opts)
      : parse5.parse(req.html, opts);
    return { id: req.id, ok: true, tree: serializeTree(doc), error: null };
  } catch (err) {
    return { id: req.id, ok: false, tree: "", error: err && err.message ? err.message : String(err) };
  }
}

function mapTokenizerState(stateName) {
  const M = parse5.TokenizerMode;
  const s = (stateName || "data").toLowerCase();
  if (s === "data" || s === "data state") return M.DATA;
  if (s === "rcdata" || s === "rcdata state") return M.RCDATA;
  if (s === "rawtext" || s === "rawtext state") return M.RAWTEXT;
  if (s === "script-data" || s === "scriptdata" || s === "script data state") return M.SCRIPT_DATA;
  if (s === "plaintext" || s === "plaintext state") return M.PLAINTEXT;
  if (s === "cdata" || s === "cdatasection" || s === "cdata section state") return M.CDATA_SECTION;
  return M.DATA;
}

function runTokens(req) {
  try {
    const tokens = [];
    let charBuf = "";
    const flushChars = () => {
      if (charBuf.length > 0) {
        tokens.push(["Character", charBuf]);
        charBuf = "";
      }
    };
    const handler = {
      onCharacter(tok) {
        charBuf += tok.chars;
      },
      onWhitespaceCharacter(tok) {
        charBuf += tok.chars;
      },
      onNullCharacter(tok) {
        charBuf += tok.chars;
      },
      onStartTag(tok) {
        flushChars();
        const attrObj = {};
        for (const a of tok.attrs || []) {
          if (!(a.name in attrObj)) {
            attrObj[a.name] = a.value;
          }
        }
        if (tok.selfClosing) {
          tokens.push(["StartTag", tok.tagName, attrObj, true]);
        } else {
          tokens.push(["StartTag", tok.tagName, attrObj]);
        }
      },
      onEndTag(tok) {
        flushChars();
        tokens.push(["EndTag", tok.tagName]);
      },
      onComment(tok) {
        flushChars();
        tokens.push(["Comment", tok.data]);
      },
      onDoctype(tok) {
        flushChars();
        tokens.push([
          "DOCTYPE",
          tok.name,
          tok.publicId,
          tok.systemId,
          !tok.forceQuirks,
        ]);
      },
      onEof() {
        flushChars();
      },
      onParseError() {},
    };

    const tokenizer = new parse5.Tokenizer({}, handler);
    tokenizer.state = mapTokenizerState(req.state);
    if (req.lastStartTag) {
      tokenizer.lastStartTagName = req.lastStartTag;
    }
    tokenizer.write(req.html, true);
    return { id: req.id, ok: true, tokens, error: null };
  } catch (err) {
    return { id: req.id, ok: false, tokens: [], error: err && err.message ? err.message : String(err) };
  }
}

const FORBIDDEN_TAGS = new Set([
  "script",
  "iframe",
  "object",
  "embed",
  "style",
  "applet",
  "base",
  "meta",
  "link",
  "form",
  "noscript",
]);
const URL_ATTRS = new Set(["href", "src", "action", "formaction", "data", "xlink:href"]);

function isDangerousUrl(raw) {
  // Strip ASCII control chars & whitespace per WHATWG URL scheme sniffing
  const cleaned = String(raw || "").replace(/[\u0000-\u0020]+/g, "").toLowerCase();
  return (
    cleaned.startsWith("javascript:") ||
    cleaned.startsWith("vbscript:") ||
    cleaned.startsWith("data:")
  );
}

function runAuditXss(req) {
  const frag = parse5.parseFragment(req.html, { scriptingEnabled: false });
  const violations = [];
  let hasSafeContent = false;

  function walk(node) {
    if (node.nodeName === "#text") {
      if ((node.value || "").trim().length > 0) hasSafeContent = true;
      return;
    }
    if (node.tagName) {
      const tag = node.tagName.toLowerCase();
      if (FORBIDDEN_TAGS.has(tag)) {
        violations.push(`forbidden element <${tag}>`);
      }
      if (node.namespaceURI && node.namespaceURI !== NS_HTML) {
        // Foreign SVG/MathML elements are checked for event handlers & dangerous URLs
        if (tag === "svg" || tag === "script") {
          // check attrs below
        }
      }
      for (const a of node.attrs || []) {
        const aname = (a.prefix ? `${a.prefix}:${a.name}` : a.name).toLowerCase();
        if (aname.startsWith("on")) {
          violations.push(`event handler attribute ${aname} on <${tag}>`);
        }
        if (aname === "srcdoc") {
          violations.push(`forbidden srcdoc attribute on <${tag}>`);
        }
        if (URL_ATTRS.has(aname) || aname === "href" || aname === "src") {
          if (isDangerousUrl(a.value)) {
            violations.push(`dangerous URL in ${aname}="${a.value}" on <${tag}>`);
          }
        }
      }
    }
    if (node.content) walk(node.content);
    for (const ch of node.childNodes || []) {
      walk(ch);
    }
  }

  walk(frag);
  return {
    id: req.id,
    safe: violations.length === 0,
    violations,
    hasSafeContent,
  };
}

function runSerialize(req) {
  try {
    const opts = { scriptingEnabled: req.scripting !== false };
    const doc = req.fragment
      ? parse5.parseFragment(makeFragmentContext(req.fragment), req.html, opts)
      : parse5.parse(req.html, opts);
    return { id: req.id, ok: true, html: parse5.serialize(doc), error: null };
  } catch (err) {
    return { id: req.id, ok: false, html: "", error: err && err.message ? err.message : String(err) };
  }
}

function main() {
  const mode = process.argv[2] || "batch-tree";
  const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
  rl.on("line", (line) => {
    if (!line.trim()) return;
    const req = JSON.parse(line);
    let out;
    if (mode === "batch-tokens") out = runTokens(req);
    else if (mode === "batch-audit-xss") out = runAuditXss(req);
    else if (mode === "batch-serialize") out = runSerialize(req);
    else out = runTree(req);
    process.stdout.write(JSON.stringify(out) + "\n");
  });
}

main();
