# lean-canonicaljson

Deterministic JSON for Lean 4: a canonical form with a machine-checked parser
and printer, plus a canonicaliser for arbitrary RFC 8259 input. `render`
produces canonical text for well-formed values, `parse` accepts exactly those
texts, and the two are inverse — no `sorry`, no Mathlib, no dependencies.

> **Variant, not the spec.** Fractions use plain decimals (`0.1`, not
> `1.0E-1`); lone-surrogate escapes are rejected because Lean `String` cannot
> represent them. Integer-only documents without lone surrogates match spec
> bytes. See [Compatibility](#compatibility).

## Install

Requires [Lean 4][lean] via `elan`; the pinned `v4.36.0` toolchain installs
automatically. A C toolchain is needed for the CLI.

```bash
git clone https://github.com/yihuang/lean-canonicaljson.git
cd lean-canonicaljson
lake build                 # library, proofs, compile-time tests
lake build canonicaljson   # CLI
```

As a Lake dependency:

```toml
[[require]]
name = "lean-json"
git = "https://github.com/yihuang/lean-canonicaljson.git"
```

Lake package `lean-json`; module/namespace `LeanJson`; executable
`canonicaljson`.

## Quick start

```lean
import LeanJson

open LeanJson

-- Arbitrary RFC 8259 text to canonical text.
#eval canonicalize "{ \"b\": 1, \"a\": [1.0, -0] }"
-- some "{\"a\":[1,0],\"b\":1}"

-- Strict parser: canonical texts only.
#eval (parse "{\"a\":1}").map Json.render
-- some "{\"a\":1}"
#eval parse "{ \"a\": 1 }"
-- none

-- Canonical by construction.
def endpoint : Canon :=
  Canon.obj [("host", Canon.str "example.com"), ("port", Canon.int 8080)]
    (by decide)

#eval endpoint.render
-- "{\"host\":\"example.com\",\"port\":8080}"

-- Bytes in, bytes out: invalid UTF-8 is rejected at the boundary.
#eval (canonicalizeBytes "{\"b\":1,\"a\":2}".toUTF8).map String.fromUTF8!
-- some "{\"a\":2,\"b\":1}"
```

```bash
./.lake/build/bin/canonicaljson '{"b":1,"a":[1.0,-0]}'
# {"a":[1,0],"b":1}
```

The document is a single argument, not a filename. Exit `0` on success, `1` on
invalid input or usage. Large inputs are limited by the OS argument size; the
library API avoids it.

## API

| Need | Entry point | Guarantee |
| --- | --- | --- |
| Arbitrary text → canonical text | `canonicalize`, `canonicalizeString` | Output re-checked with proved `wfB` |
| Arbitrary bytes → canonical bytes | `canonicalizeBytes` | Validates UTF-8, then the same `wfB` check |
| Canonical text → value | `parse`, `Canon.parse` | Proved sound and complete |
| Canonical bytes → value | `parseBytes`, `Canon.parseBytes` | Same guarantee; invalid UTF-8 rejected |
| Value → canonical text | `Json.render` (`WF` values), `Canon.render` | Proved canonical for `WF` |
| Value → canonical bytes | `Json.renderBytes`, `Canon.renderBytes` | UTF-8 of the proved rendering |
| Construct in code | `Canon.int/str/arr/obj/obj?` | Type-level `WF` proof |
| Parse a number literal | `Num.ofDecimal`, `Json.ofDecimal` | Exact, validates `WF` |
| Refine a tree | `Canon.ofJson?`, `wfB` | Decision procedure for `WF` |

`Canon` is `{ val : Json // val.WF }`: canonical numbers, and strictly
increasing object keys by Unicode code point at every level.

For speed, use `Fast.parseString` (`String`), `Fast.parse` (`ByteArray`) and
`Fast.render`: they accept the same language and produce the same text
(`parseString_iff`, `render_eq`) with a byte-cursor engine.  The printer uses
`Nat.repr` and string slices for numbers instead of `NatLit` lists, and the
scanner validates UTF-8 while decoding each string rather than making a separate
whole-document pass.

The fast entry points form a trust ladder:

| Entry point | Sound | Complete | Cost |
| --- | --- | --- | --- |
| `Fast.parse`, `Fast.parseString`, `Fast.scan` | proved | proved | fast path, plus a second, `List Char` parse when the fast path declines |
| `Fast.parseChecked` | proved | fast path only, no fallback | fast path only |
| `Fast.parseUnchecked` (`scanFast`) | trusted | trusted | fastest |

*Sound* means whatever is returned is well formed and renders to the input
(`parse_sound`, `parseChecked_sound`); *complete* means every canonical
rendering is accepted (`parse_iff`).  The fallback is what makes completeness
unconditional: the raw scanner's own completeness is not yet proved, only
exercised (see the testing section).  `parseChecked` is `parse` without that
fallback, so it never scans a rejected document twice; retiring the fallback
entirely reduces to one lemma, `scanFast (renderBytes j) = some j` for `j.WF`,
whose conditional use is already isolated as
`parseChecked_render_of_scanFast`.  `parse`, `render` and `parseBytes` remain
the `List Char` reference and the proof scaffolding.

The canonical form and its proofs are stated on `List Char` (`Json.chars`): one
character per construct, so the inductions stay structural and the definitions
read like the specification. `ByteArray` is the wire type; `LeanJson.Bytes`
proves the boundary, so byte callers get the same theorems without a second,
unverified printer. A `ByteArray` input additionally rejects invalid UTF-8 —
which a `String` cannot even represent — but that is *not* a substitute for
rejecting lone-surrogate escapes: `"\uD800"` is ASCII, hence valid UTF-8, and
is still rejected by the escape parser. Byte comparison is likewise not
code-point comparison once escapes are involved (`"\u0000"` starts with
`0x5C`, sorting after `"a"`), so key order is still decided on decoded
characters.

`Basic` through `Canon` and `Bytes` are verified. `Canonicalize` is not: its
output is re-checked with `wfB`, and its input language and normalisation are
tested, not proved. Lean's kernel and compiler are trusted as usual.

> `Json.render` does not normalise: it assumes a well-formed tree and can emit
> `1.0` or unsorted keys on arbitrary `Json`. Use `canonicalize`, `Canon`, or
> `Canon.ofJson?`.

### Hashing or signing

Canonicalise the received text, not an object re-encoded by a runtime:

```lean
def canonicalBytes (doc : ByteArray) : Except String ByteArray :=
  match canonicalizeBytes doc with
  | some b => .ok b
  | none => .error "invalid JSON"
```

Both spellings below produce identical bytes:

```lean
#eval canonicalize "{\"a\":1.0}" == canonicalize "{\"a\":1e0}"
-- true
```

Format version `0.1.0`; until `1.0`, pin a commit in production.

## Canonical form

| Rule | Implementation |
| --- | --- |
| UTF-8, no insignificant whitespace | `Json.chars` emits none |
| Members ordered by UCS code point | `strLtGo`, `SortedKeys` |
| Integers: no `-0`, point, exponent, or leading zeros | `Num.int` |
| Non-integers: plain decimal, no trailing fractional zero, no exponent | `Num.dec` |
| Minimal escapes: `\b \t \n \f \r \" \\`, uppercase `\u00XX` for other C0 | `escapeChar` |
| No raw C0, no unnecessary escapes | strict parser rejects both |
| Lone surrogates | unsupported; escapes rejected |

**Numbers.** `Num` is an `Int`, or `mantissa / 10^scale` with `scale ≥ 1` and a
mantissa not divisible by 10. No binary floats.

| Input | Canonical |
| --- | --- |
| `1`, `1.0`, `1e0`, `10.0e-1` | `1` |
| `-0`, `-0.0`, `-0e10` | `0` |
| `1e2`, `1.0E+2` | `100` |
| `0.1`, `0.10`, `1.0E-1` | `0.1` |
| `-2.5e-3` | `-0.0025` |
| `1e-7` | `0.0000001` |
| `1e400` | `1` followed by 400 zeros |

**Strings.** Valid surrogate pairs are combined; code points above U+FFFF are
emitted raw in minimal UTF-8.

| Input | Canonical |
| --- | --- |
| `"\u0041"`, `"A"` | `"A"` |
| `"\/"`, `"/"` | `"/"` |
| `"\u0008"` | `"\b"` |
| `"\u001B"`, `"\u001b"` | `"\u001B"` |
| `"\uD83D\uDE03"` | `"😃"` |
| `"\uDEAD"`, `"\uD800"` | rejected |

**Objects.** Names compare by code point of the decoded string, not UTF-16 code
units: U+E000 (57344) sorts before U+10000 (65536), although `D800 < E000` in
UTF-16. Duplicate names keep the last occurrence, then members are sorted:
`{"a":1,"a":2}` ↦ `{"a":2}`.

**Accepted input.** `canonicalize` accepts a superset of RFC 8259: any JSON
whitespace, number spelling, or escape (including `\/`, lowercase hex, surrogate
pairs), unsorted or duplicate names, and also leading zeros (`01` → `1`) and
trailing commas (`[1,]` → `[1]`). It rejects unescaped C0 controls, unknown or
truncated escapes, lone surrogates, `+1`, `.5`, `1.`, `NaN`, `Infinity`,
comments, a BOM, and trailing non-whitespace. For strict validation, validate
before calling.

## Compatibility

| Aspect | JSON Canonical Form | Here |
| --- | --- | --- |
| Integers, strings, ordering, whitespace | see spec | same |
| Non-integer numbers | exponential `1.0E-1` | plain decimal `0.1` |
| Numeric precision | not prescribed; often IEEE-754 double | exact, never rounded |
| Lone surrogates | preserved as `\uDxxx` | rejected |

* Integer-only documents without lone surrogates hash identically to spec
  implementations.
* Any non-integer changes the bytes; if the other side rounds to double, values
  beyond double precision change too.
* The upstream harness passes a **file path** and expects exponential notation,
  so `canonicaljson` is not a drop-in. A wrapper can adapt the calling
  convention, not the output format:

```sh
#!/bin/sh
exec /path/to/.lake/build/bin/canonicaljson "$(cat "$1")"
```

For spec-exact bytes use a spec-compliant implementation such as
[`canonicaljson-go`][cjs-go]. Do not mix formats in one protocol.

## What is proved

| Theorem | Statement | Module |
| --- | --- | --- |
| `wfB_iff` | `wfB j = true ↔ j.WF` | `Decidable` |
| `parse_sound` | `parse s = some j → j.WF ∧ j.render = s` | `Soundness` |
| `parse_render` | `j.WF → parse j.render = some j` | `Roundtrip` |
| `render_injective` | `WF` values with equal render are equal | `Roundtrip` |
| `parse_render_bijection` | `parse` and `render` are inverse on `{j // j.WF}` | `Roundtrip` |
| `parseBytes_sound` | `parseBytes b = some j → j.WF ∧ j.renderBytes = b` | `Bytes` |
| `parseBytes_render` | `j.WF → parseBytes j.renderBytes = some j` | `Bytes` |
| `parseBytes_render_iff` | `parseBytes b = some j ↔ j.WF ∧ j.renderBytes = b` | `Bytes` |
| `canonicalize_sound` | `canonicalize s = some t → ∃ j, j.WF ∧ j.render = t` | `Canonicalize` |
| `fuel_bound` | `parseFuel` (`4n + 20`) suffices for every value | `Bounds` |

`WF` requires canonical numbers and strictly increasing keys at every level. The
public parser consumes the whole input, then requires `wfB j` and
`j.chars == cs`; hence it accepts exactly the canonical texts.

## Testing and limits

* `LeanJson/Tests.lean` contains `#guard` checks run by `lake build`, including
a differential agreement check between the byte scanner and the reference
  parser on adversarial input, and the same check for the fallback-free
  `Fast.parseChecked`.
* `python3 test/fuzz.py [count] [seed]` compares the canonicaliser with an
  independent Python implementation, feeds each result through the strict
  parser, and requires the checked, fallback-free and unchecked byte scanners
  to agree with the reference parser on canonical texts (and the checked ones
  on raw inputs).  The unchecked path is tested directly so the fallback cannot
  hide scanner incompleteness.
* `lake build bench` builds a native benchmark harness (needs a C toolchain).
* `Fast.parse` falls back to the reference parser when the scanner declines or
  the check fails, so a rejected document can be scanned twice (11.7 ms versus
  3.9 ms for `Fast.parseChecked` on the 120 KB bench document); `Fast.parseChecked`
  avoids that at the cost of not rescuing a (hypothetical) scanner gap.  Bound
  input size for untrusted data.
* `canonicalize` expands exponents (`1e1000000` = a million digits); object
  sorting is quadratic in member count; the whole document is held in memory.
* Bound input size and exponent magnitude for untrusted data.

## Design notes

* **`List Char` core, `ByteArray` boundary** keeps the proofs structural: the
  canonical form is stated on characters, and `Bytes` proves the UTF-8 bridge
  (`String.fromUTF8?_utf8Encode_ofList`, `String.toUTF8_of_fromUTF8?`) so the
  byte API inherits `parse_sound`/`parse_render` instead of restating them.
* **Strict `parse`** makes the bijection sharp; lenient input goes through
  `canonicalize`.
* **Unverified front-end** keeps the proof small; `wfB` guarantees its output.
* **Exact decimals** avoid float rounding and platform differences, at the cost
  of byte incompatibility for fractions.
* **Last-wins duplicates** match ECMAScript and Python; reject upstream if you
  need stricter semantics.

## Layout

`Basic` (AST, numbers, renderer, `wfB`); `Parser`/`Proofs`/`Completeness`
(parsing and completeness); `Bounds`/`Roundtrip`/`Soundness`/`Decidable`
(proofs); `Canon` (refinement); `Bytes` (UTF-8 byte boundary); `Canonicalize`
(front-end); `Tests`; CLI in `CanonicalJson.lean`; differential testing in
`test/`.

## Roadmap

* Spec-conformant exponential number mode, as a separate canonical form.
* Full lone-surrogate support; strict RFC 8259 input mode.
* `O(m log m)` sorting, input limits, streaming.

## References

* [JSON Canonical Form][spec] — the specification, with the deviations above.
* [RFC 8259][rfc8259] — JSON.
* [RFC 8785][rfc8785] — JCS; a different form (UTF-16 ordering, ECMAScript
  numbers). Do not mix.
* [RFC 7638][rfc7638] — JWK thumbprints.
* [`canonicaljson-go`][cjs-go] — spec-compliant reference implementation.

[spec]: https://gibson042.github.io/canonicaljson-spec/
[rfc8259]: https://www.rfc-editor.org/rfc/rfc8259
[rfc8785]: https://www.rfc-editor.org/rfc/rfc8785
[rfc7638]: https://www.rfc-editor.org/rfc/rfc7638
[cjs-go]: https://github.com/gibson042/canonicaljson-go
[lean]: https://lean-lang.org/
