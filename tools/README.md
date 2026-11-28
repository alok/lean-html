# lean-html Differential Testing, DoS, & XSS Oracle Harness

Reproducible WHATWG HTML5 (`html5lib/html5lib-tests`) tree-construction & tokenizer runner,
grammar/mutation differential fuzzer with `ddmin` shrinking, HTML5 DoS stress suite, and
`parse5`-backed OWASP XSS sanitizer verifier.

## Quickstart

```bash
# 1. Fetch pinned html5lib-tests (commit 9329e64694: full tree-construction + tokenizer) + real-world HTML
cd tools && uv run fetch_corpus.py

# 2. Benchmark HTML5 reference oracles on all 1,792 tree-construction + 6,800+ tokenizer cases
uv run suite_runner.py --benchmark-oracles
uv run suite_runner.py --engine parse5 --mode all --check-real-world

# 3. Run against Lean html-cli (single or fast manifest batch mode)
uv run suite_runner.py --engine lean-batch --bin ../.lake/build/bin/html-cli --mode all --check-real-world
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/html-cli --count 2000 --dos --xss
uv run diff_fuzz.py --target lean-batch --bin ../.lake/build/bin/html-cli --replay-regressions

# 4. Self-test harness & strict mypy
uv run mypy fetch_corpus.py oracle.py suite_runner.py diff_fuzz.py test_harness.py
uv run pytest -v test_harness.py
```

## Expected Lean `html-cli` Protocol (`docs/SPEC.md` §7.2)

### Single-input commands (stdin -> stdout, exit 0 on success, non-zero on error)
- `html-cli tree [--script-on]` -> `html5lib-tests` `#document` tree dump
- `html-cli fragment --context <ctx> [--script-on]` -> `html5lib-tests` fragment tree dump
- `html-cli tokens [--state <state>] [--last-start-tag <tag>]` -> `html5lib-tests` tokenizer JSON array
- `html-cli sanitize [--fragment]` -> sanitized HTML

### Fast Manifest Batch Protocol (`===CASE <id> OK|ERR <utf8_byte_len>`)
- `html-cli batch-tree [--script-on] <manifest.tsv>`: `<id>\t<filepath>[\tscript-on|script-off]`
- `html-cli batch-fragment [--script-on] <manifest.tsv>`: `<id>\t<context>\t<filepath>[\tscript-on|script-off]`
- `html-cli batch-tokens <manifest.tsv>`: `<id>\t<state>\t<lastStartTag>\t<filepath>`
- `html-cli batch-sanitize [--fragment] <manifest.tsv>`: `<id>\t<filepath>`
