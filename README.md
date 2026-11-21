# lean-json

A small, fully verified **strict JSON** implementation in Lean 4.

The parser accepts exactly the canonical language produced by the printer, and
the two directions are proven inverse on well-formed values:

* `parse_render (j) (hj : j.WF) : parse j.render = some j`
* `render_injective` : `render` is injective on well-formed values
* `parse_render_bijection` packages both facts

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

## Build

```bash
lake build
```

The development contains no `sorry`/admit.
