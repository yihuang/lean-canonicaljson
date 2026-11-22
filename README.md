# lean-json

A Lean 4 implementation of a **canonical JSON** format in the spirit of
[JSON Canonical Form](https://gibson042.github.io/canonicaljson-spec/), with a
machine-checked parser/printer core and an executable canonicaliser for
arbitrary RFC 8259 input.

Simplifications relative to the specification (deliberate, and documented
below): non-integers are written as ordinary decimals instead of scientific
notation, and lone surrogates are unsupported (Lean `String`s cannot hold them).

* The **canonical form** follows the specification except for the two
  simplifications above.
* `render` produces canonical text for every well-formed value.
* `parse` accepts *exactly* the canonical texts and nothing else; it is a
  bijection with `render`, with inverse `render` (proved).
* `canonicalize` turns any RFC 8259 document (whitespace, any number spelling,
  any escape spelling, unsorted/duplicate member names) into canonical text and
  re-validates the result with the verified `wfB` predicate.

```lean
import LeanJson

-- the example from the specification
#eval canonicalize "{ \"whitespace\": \" \\u0009\\u000a\\u000d\" }"
-- some "{\"whitespace\":\" \\t\\n\\r\"}"

-- canonical texts parse and re-render unchanged
#eval (parse "{\"a\":1,\"b\":[0.1,true]}").map Json.render
```

## Specification conformance

| Canonical-form requirement | Implementation |
| --- | --- |
| UTF-8, no insignificant whitespace | `Json.chars` / `Json.render`; inter-token whitespace is never emitted |
| members ordered by UCS code point of their names | `strLtGo`, `SortedKeys`; comparison is on the code points of the `String`, not UTF-16 code units |
| lone surrogates preserved (`U+D800`–`U+DFFF`) | **not supported**: strings are Lean `String`s, which cannot represent lone surrogates; such escapes are rejected (well-formed UTF-16 pairs are combined) |
| integers without sign for zero, without `.`, exponent or leading zeros | `Num.int`; `-0` and `0.0` both canonicalise to `0` |
| non-integers: **simplified to ordinary decimal notation** — sign, integer part, `.`, fractional digits without a trailing zero; no exponent (the specification instead requires `d.ddd E e`) | `Num.dec`, canonicality predicate `Num.WF` |
| strings in minimal-length UTF-8, two-character escapes `\b \t \n \f \r \" \\` where possible | `escapeChar` |
| `\u00xx` uppercase for remaining C0 controls; everything else raw | `escapeChar` |
| no raw C0 controls; no escape for characters that can be represented directly | `parseStringChars` rejects non-minimal escapes; `escapeChar` emits raw characters for them |

Number normalisation, e.g.:

| input | canonical form |
| --- | --- |
| `1.0`, `1`, `1e0`, `10.0e-1` | `1` |
| `-0`, `-0.0`, `-0e10` | `0` |
| `1e2` | `100` |
| `0.1`, `0.10`, `1.0E-1` | `0.1` |
| `10.1`, `101e-1` | `10.1` |
| `1.5` | `1.5` |
| `-2.5e-3` | `-0.0025` |
| `1e-7` | `0.0000001` |

Exponent notation is accepted on input (and normalised away); the canonical
output never uses it.

Strings are native Lean `String`s; well-formed UTF-16 surrogate pairs in escapes
are combined, while lone-surrogate escapes are rejected:

```
"\uD83D\uDE03"  ↦  "😃"
"\uDEAD"        ↦  rejected (not representable)
"\u0041"        ↦  "A"
"\u0008"        ↦  "\b"
```

## Verified core

The verified part is `LeanJson.Basic`, `Parser`, `Proofs`, `Completeness`,
`Bounds`, `Roundtrip`, `Soundness`, `Decidable` and `Canon`; it contains no
`sorry`/`admit`.

Round-trip (`LeanJson/Roundtrip.lean`):

* `parse_render (j) (hj : j.WF) : parse j.render = some j`
* `render_injective` : `render` is injective on well-formed values
* `parse_render_bijection` : `parse` and `render` are mutually inverse between
  well-formed values and canonical texts

Soundness (`LeanJson/Soundness.lean`):

* `parse_sound : parse s = some j → j.WF ∧ s = j.render`
* `parse_render_iff : parse s = some j ↔ j.WF ∧ j.render = s`
* `parse_some_iff : (∃ j, parse s = some j) ↔ ∃ j, j.WF ∧ j.render = s`
* `parseChars_iff : parseChars cs = some j ↔ j.WF ∧ j.chars = cs`

The public parser is a validator: it checks the result is well formed (`wfB`)
and that its canonical rendering is exactly the input text.  Hence the accepted
language is, by construction, the set of canonical texts.

Well-formedness (`Json.WF`) means: canonical numbers (`Num.WF`) and strictly
increasing keys at every level (`SortedKeys`).  Strings are native `String`s,
so they need no separate well-formedness condition.  Integers are represented by Lean's `Int`, which is
arbitrary precision and has no `-0`, so the integer branch of `Num` is
canonical by construction.  A non-integer is stored as
`mantissa / 10 ^ scale` (with `scale ≥ 1` and a mantissa not divisible by 10),
so `Num.WF` only asks that `scale ≠ 0` and the mantissa's last digit is nonzero.  `wfB` is the executable checker, with
`wfB_iff : wfB j = true ↔ j.WF` and a `Decidable` instance for `Json.WF`.

The parser fuel is the linear function `parseFuel n = 4 * n + 20`; `fuel_bound`
proves it sufficient for every rendered value, so the bijection holds for
inputs of any size.

## Canonicaliser front-end

`LeanJson/Canonicalize.lean` adds `canonicalize : String → Option String`
(and `canonicalizeString : String → Except String String`) for arbitrary RFC
8259 documents:

* insignificant whitespace is accepted everywhere;
* any valid number literal is normalised to a plain decimal (arbitrary
  precision, no floating point, exponent notation expanded);
* all JSON escapes are accepted, including `\/`, lowercase hex, and UTF-16
  surrogate pairs; lone surrogates are rejected (Lean `String` cannot hold them);
* member names are re-sorted by code point; duplicate names keep the **last**
  occurrence (the usual JSON object convention).

The front-end is intentionally thin and is *not* part of the machine-checked
development.  Its result is validated with the verified `wfB`, so it only ever
returns the canonical rendering of a well-formed value; its conformance to the
specification is covered by the test suite.

## API

```lean
-- strict, verified parser (accepts canonical texts only)
Json.parse : String → Option Json
Json.render : Json → String
Json.WF : Json → Prop
wfB : Json → Bool

-- arbitrary-input canonicaliser
canonicalize : String → Option String
canonicalizeString : String → Except String String

-- numbers: integers are Lean `Int`s (arbitrary precision, no `-0`)
Json.num (.int (-42)) : Json
Canon.int (-42) : Canon

-- native String values
Json.ofString "hi" : Json
Canon.ofString "hi" : Canon
Canon.str "hi" : Canon
Json.ofDecimal "0.1" : Option Json     -- some (0.1)

-- refinement type carrying the canonicality proof
Canon.parse : String → Option Canon
Canon.render : Canon → String
Canon.obj : List (JStr × Canon) → SortedStrings (kvs.map Prod.fst) → Canon
```

Strings are Lean `String`s (`JStr` is an alias for `String`).  Escapes are
minimised as the specification requires.  The two deliberate deviations are
plain-decimal numbers (no exponential notation) and rejecting lone surrogates
(`U+D800`–`U+DFFF`), since `String` cannot represent them.  `JStr.ofString` / `JStr.toString` are identities kept for
API symmetry.

## Build and test

```bash
lake build                 # library and proofs
lake build canonicaljson   # command-line canonicaliser (needs a C toolchain)
```

The executable `canonicaljson` is compatible with the validation harness of the
specification repository: it takes one JSON document as its first argument,
writes its canonical form and exits 0 on success.

```bash
./.lake/build/bin/canonicaljson '{"b":1,"a":[1.0,-0]}'
# {"a":[1,0],"b":1}
```

`LeanJson/Tests.lean` contains compile-time checks (via `#guard`) for the
specification's example (re-expressed with plain-decimal numbers and without
lone surrogates), number normalisation, escape
minimisation, surrogate-pair handling, member ordering/deduplication, strict-parser rejections and
canonicaliser/parser round-trips.  `test/` contains a Python reference
implementation and a differential fuzzer used to cross-check the canonicaliser
(and the verified parser on canonical texts) against an independent
implementation of the specification:

```bash
python3 test/fuzz.py
```

## Notes and limitations

* `parse` is strict by design: it accepts a document iff it is already
  canonical, which makes the bijection theorem sharp.  Use `canonicalize` for
  arbitrary input.
* The canonicaliser performs a linear number of list operations; sorting,
  deduplication and number normalisation are not optimised for huge documents.
* Very large integer exponents expand to plain decimal integers, as the
  specification requires (e.g. `1e100000` is rendered as `1` followed by
  100000 zeros).
* Strings above `U+001F` other than `"` and `\` are emitted raw, as required,
  including `DEL` and the Unicode line separators.
* Non-integers use ordinary decimal notation, not the specification's
  exponential form; this is a deliberate simplification for now.
* Exponents on input can expand to very long plain decimals (e.g. `1e-100000`).
* Lone-surrogate escapes are rejected rather than replaced, so the
  specification's `"lone surrogate":"\uDEAD"` example is unsupported.  This is
  the only deviation from JSON Canonical Form; everything else is implemented
  exactly.
