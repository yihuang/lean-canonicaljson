/-
  Parser for canonical JSON texts.

  The parser accepts exactly the language produced by `Json.chars` (see
  `LeanJson.Soundness` and `LeanJson.Completeness`):  no whitespace, object
  members in strictly increasing code-point order, canonical numbers (integers
  in plain decimal, non-integers as ordinary decimals with no trailing
  fractional zero) and canonical string escapes (`\b \t \n \f \r \" \\`,
  uppercase `\u00xx`).
-/
import LeanJson.Basic

namespace LeanJson

/-! ## Numbers -/

/-- Read a (possibly empty) sequence of decimal digits. -/
def parseDigits : List Char → List Digit × List Char
  | c :: cs =>
      match Digit.ofChar? c with
      | some d =>
          let (ds, rest) := parseDigits cs
          (d :: ds, rest)
      | none => ([], c :: cs)
  | [] => ([], [])

/-- Parse a canonical natural-number literal. -/
def parseNatLit : List Char → Option (NatLit × List Char)
  | '0' :: rest => some (.zero, rest)
  | c :: rest =>
      if h : 0x31 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
        let first : Fin 9 := ⟨c.toNat - 0x31, by omega⟩
        let (ds, rest') := parseDigits rest
        some (.nonzero first ds, rest')
      else
        none
  | [] => none

/-- The integer with sign `neg` and canonical magnitude literal `lit`. -/
def mkInt (neg : Bool) (lit : NatLit) : Num :=
  .int (if neg then -(Int.ofNat lit.val) else Int.ofNat lit.val)

/-- Parse a canonical number after its sign.  Non-integers are ordinary
decimals: `whole.frac`, with no trailing fractional zero. -/
def parseNumSign (neg : Bool) (cs : List Char) : Option (Num × List Char) :=
  match parseNatLit cs with
  | none => none
  | some (lit, rest) =>
      match rest with
      | '.' :: c :: cs' =>
          match Digit.ofChar? c with
          | some _ =>
              let (ds, rest') := parseDigits (c :: cs')
              let mantissa : Nat := digitsValue (lit.digitList ++ ds)
              if mantissa % 10 = 0 then none
              else
                let signed : Int :=
                  if neg then -(Int.ofNat mantissa) else Int.ofNat mantissa
                some (.dec signed ds.length, rest')
          | none =>
              if neg = true ∧ lit = .zero then none
              else some (mkInt neg lit, rest)
      | _ =>
          if neg = true ∧ lit = .zero then none
          else some (mkInt neg lit, rest)

/-- Parse a canonical number, with an optional leading minus sign. -/
def parseNum : List Char → Option (Num × List Char)
  | '-' :: cs => parseNumSign true cs
  | cs => parseNumSign false cs

/-! ## Strings -/

/-- Parse the contents of a canonical JSON string, after the opening quote.
Lone-surrogate escapes are rejected: Lean `String`s cannot represent them. -/
def parseStringChars : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: 'b' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\x08' :: cs, r)
      | none => none
  | '\\' :: 't' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\x09' :: cs, r)
      | none => none
  | '\\' :: 'n' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\x0A' :: cs, r)
      | none => none
  | '\\' :: 'f' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\x0C' :: cs, r)
      | none => none
  | '\\' :: 'r' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\x0D' :: cs, r)
      | none => none
  | '\\' :: '"' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('"' :: cs, r)
      | none => none
  | '\\' :: '\\' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\\' :: cs, r)
      | none => none
  | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
      match hexVal? h1, hexVal? h2, hexVal? h3, hexVal? h4 with
      | some n1, some n2, some n3, some n4 =>
          let n := n1 * 0x1000 + n2 * 0x100 + n3 * 0x10 + n4
          if n < 0x20 ∧ n ≠ 0x08 ∧ n ≠ 0x09 ∧ n ≠ 0x0A ∧ n ≠ 0x0C ∧ n ≠ 0x0D then
            match parseStringChars rest with
            | some (cs, r) => some (Char.ofNat n :: cs, r)
            | none => none
          else
            none
      | _, _, _, _ => none
  | '\\' :: _ => none
  | c :: rest =>
      if c.toNat < 0x20 then
        none
      else
        match parseStringChars rest with
        | some (cs, r) => some (c :: cs, r)
        | none => none

/-- Parse a complete canonical JSON string literal. -/
def parseString : List Char → Option (JStr × List Char)
  | '"' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some (String.ofList cs, r)
      | none => none
  | _ => none

/-! ## Values -/

/-- Reject objects whose keys are not in canonical (strictly increasing) order.
In particular this rejects duplicate keys. -/
def checkObj (kvs : List KV) : Option (List KV) :=
  if sortedKeysB kvs then some kvs else none

mutual
  /-- Parse a JSON value, using `fuel` to guarantee termination. -/
  def parseValue : Nat → List Char → Option (Json × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        match cs with
        | [] => none
        | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
        | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
        | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
        | '[' :: rest =>
            match parseElems fuel rest with
            | some (xs, rest') => some (.arr xs, rest')
            | none => none
        | '{' :: rest =>
            match parseMembers fuel rest with
            | some (kvs, rest') =>
                match checkObj kvs with
                | some kvs' => some (.obj kvs', rest')
                | none => none
            | none => none
        | '"' :: _ =>
            match parseString cs with
            | some (s, rest) => some (.str s, rest)
            | none => none
        | '-' :: _ =>
            match parseNum cs with
            | some (n, rest) => some (.num n, rest)
            | none => none
        | c :: _ =>
            if 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
              match parseNum cs with
              | some (n, rest) => some (.num n, rest)
              | none => none
            else
              none

  /-- Parse an array's elements after the opening `[`, up to and including `]`. -/
  def parseElems : Nat → List Char → Option (List Json × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        match cs with
        | ']' :: rest => some ([], rest)
        | _ =>
            match parseValue fuel cs with
            | some (x, rest) =>
                match rest with
                | ']' :: rest' => some ([x], rest')
                | ',' :: rest' =>
                    match rest' with
                    | ']' :: _ => none
                    | _ =>
                        match parseElems fuel rest' with
                        | some (xs, rest'') => some (x :: xs, rest'')
                        | none => none
                | _ => none
            | none => none

  /-- Parse an object's members after the opening `{`, up to and including `}`. -/
  def parseMembers : Nat → List Char → Option (List KV × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        match cs with
        | '}' :: rest => some ([], rest)
        | _ =>
            match parseString cs with
            | some (k, rest1) =>
                match rest1 with
                | ':' :: rest2 =>
                    match parseValue fuel rest2 with
                    | some (v, rest3) =>
                        match rest3 with
                        | '}' :: rest' => some ([.mk k v], rest')
                        | ',' :: rest' =>
                            match rest' with
                            | '}' :: _ => none
                            | _ =>
                                match parseMembers fuel rest' with
                                | some (ms, rest'') => some (.mk k v :: ms, rest'')
                                | none => none
                        | _ => none
                    | none => none
                | _ => none
            | none => none
end

/-- Run the parser with explicit fuel, accepting only a complete document.  The
result must be well formed and its canonical rendering must be the input
itself, so the accepted language is exactly the canonical texts. -/
def parseWithFuel (fuel : Nat) (cs : List Char) : Option Json :=
  match parseValue fuel cs with
  | none => none
  | some p =>
      if p.2 = [] ∧ wfB p.1 && p.1.chars == cs then some p.1 else none

/-- Parse a canonical JSON document.  The fuel is a safe linear bound on the
input size. -/
def parse (s : String) : Option Json :=
  parseWithFuel (parseFuel s.toList.length) s.toList

/-- Parse a canonical JSON document from a list of characters. -/
def parseChars (cs : List Char) : Option Json :=
  parseWithFuel (parseFuel cs.length) cs

end LeanJson
