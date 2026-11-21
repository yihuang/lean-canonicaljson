# lean-json

A small, fully verified **strict JSON** implementation in Lean 4.

The parser accepts *exactly* the canonical language produced by the printer,
and the two directions are proven inverse on well-formed values.

Completeness (printer → parser), `LeanJson/Completeness.lean`,
`LeanJson/Bounds.lean`, `LeanJson/Roundtrip.lean`:

* `parse_render (j) (hj : j.WF) : parse j.render = some j`
* `render_injective` : `render` is injective on well-formed values

Soundness (parser → printer), `LeanJson/Soundness.lean`:

* `parse_sound : parse s = some j → j.WF ∧ s = j.render`
* `parseChars_sound : parseChars cs = some j → j.WF ∧ cs = j.chars`
* `parse_render_iff : parse s = some j ↔ j.WF ∧ j.render = s`
* `parse_some_iff : (∃ j, parse s = some j) ↔ ∃ j, j.WF ∧ j.render = s`
* `parseChars_iff : parseChars cs = some j ↔ j.WF ∧ cs = j.chars`

Together these give the promised bijection
(`parse_render_bijection_strong`): `parse` is a bijection between canonical
texts and well-formed values, with inverse `render`.

The fuel used by the public parser is the single linear function
`parseFuel n = 4 * n + 20` (`LeanJson/Basic.lean`), and `fuel_bound` proves it is
sufficient for every rendered value, so `parse` and `render` are inverse for
inputs of *any* size.

## Canonical syntax

The accepted language is deliberately strict and whitespace-free:

* no whitespace anywhere;
* objects preserve insertion order and may not contain duplicate keys;
* numbers are canonical: optional `-`, no leading zeroes, optional `.digits`,
  optional `e`/`e-` with a canonical natural exponent (no `+`, no `e02`);
* strings use the canonical escapes `\"`, `\\`, and `\u00XX` (uppercase hex)
  for control characters below `U+0020`; other characters are raw;
* arrays/objects reject trailing commas and trailing input.

Because number literals are stored in their canonical spelling (rather than
normalised to a mathematical value), serialisation is exact.

## API

```lean
import LeanJson

open LeanJson

#eval (parse "{\"a\":[1,true,null]}").map Json.render
-- some "{\"a\":[1,true,null]}"

#eval (parse "[01]")        -- none (leading zero)
#eval (parse "[1,]")        -- none (trailing comma)
#eval (parse "{\"a\":1,\"a\":2}") -- none (duplicate key)
#eval (parse "\"\\n\"")     -- none (non-canonical escape)
```

Values are built with:

```lean
inductive Json where
  | null | bool (b : Bool) | num (n : Num) | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List KV)
```

`Json.WF` is the well-formedness predicate (unique object keys at every
level). `Json.render` produces the canonical text.

Well-formedness is decidable (`LeanJson/Decidable.lean`).  Because `Json.WF`
itself is defined by well-founded recursion, the executable check is `wfB`:

```lean
#eval wfB (.obj [.mk "a" .null, .mk "a" .null])       -- false
#eval wfB (.obj [.mk "a" .null, .mk "b" (.arr [])])   -- true

example (j : Json) : wfB j = true ↔ j.WF := wfB_iff j
-- `Json.WF` also has a `Decidable` instance:
example (j : Json) : Decidable j.WF := inferInstance
```

## Build

```bash
lake build
```

The development contains no `sorry`/admit.

## Notes and limitations

* The parser, renderer and well-formedness checker are direct recursive
  functions (not tail recursive), so very large inputs use stack proportional
  to the nesting/string length.  Objects are checked for duplicate keys with
  `List.Nodup`, which is quadratic in the number of members.
* The accepted language is a strict subset of RFC 8259: whitespace, uppercase
  `E`, `+` exponents, leading zeroes, lower-case hex escapes, trailing commas
  and duplicate keys are all rejected.  Interoperability therefore requires
  canonicalising with another implementation first.
* Number literals are kept verbatim, so `-0`, `0`, `1e0` and `1` are distinct
  `Json` values; `DecidableEq Json` is syntactic.
* Characters above `U+001F` other than `"` and `\` are emitted raw (including
  `DEL` and the Unicode line separators); surrogate code points are not
  escaped.
