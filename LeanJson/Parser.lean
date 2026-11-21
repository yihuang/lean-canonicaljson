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

/-- Parse an optional fractional part, including the leading `.`. -/
def parseFrac : List Char → Option Frac × List Char
  | '.' :: c :: rest =>
      match Digit.ofChar? c with
      | some d =>
          let (ds, rest') := parseDigits rest
          (some ⟨d, ds⟩, rest')
      | none => (none, '.' :: c :: rest)
  | cs => (none, cs)

/-- Parse an optional exponent, including the leading `e`. -/
def parseExp : List Char → Option (Bool × NatLit) × List Char
  | 'e' :: '-' :: cs =>
      match parseNatLit cs with
      | some (e, rest) => (some (true, e), rest)
      | none => (none, 'e' :: '-' :: cs)
  | 'e' :: cs =>
      match parseNatLit cs with
      | some (e, rest) => (some (false, e), rest)
      | none => (none, 'e' :: cs)
  | cs => (none, cs)

/-- Parse a canonical number. -/
def parseNum : List Char → Option (Num × List Char)
  | '-' :: cs =>
      match parseNatLit cs with
      | some (intPart, rest1) =>
          let (frac, rest2) := parseFrac rest1
          let (exp, rest3) := parseExp rest2
          some (⟨true, intPart, frac, exp⟩, rest3)
      | none => none
  | cs =>
      match parseNatLit cs with
      | some (intPart, rest1) =>
          let (frac, rest2) := parseFrac rest1
          let (exp, rest3) := parseExp rest2
          some (⟨false, intPart, frac, exp⟩, rest3)
      | none => none

/-! ## Strings -/

/-- Parse the contents of a canonical JSON string, after the opening quote. -/
def parseStringChars : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: '"' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('"' :: cs, r)
      | none => none
  | '\\' :: '\\' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some ('\\' :: cs, r)
      | none => none
  | '\\' :: 'u' :: '0' :: '0' :: c₁ :: c₂ :: rest =>
      match hexVal? c₁, hexVal? c₂ with
      | some h₁, some h₂ =>
          let n := h₁.val * 16 + h₂.val
          if _h : n < 0x20 then
            match parseStringChars rest with
            | some (cs, r) => some (Char.ofNat n :: cs, r)
            | none => none
          else
            none
      | _, _ => none
  | '\\' :: _ => none
  | c :: rest =>
      if c.toNat < 0x20 then
        none
      else
        match parseStringChars rest with
        | some (cs, r) => some (c :: cs, r)
        | none => none

/-- Parse a complete canonical JSON string literal. -/
def parseString : List Char → Option (String × List Char)
  | '"' :: rest =>
      match parseStringChars rest with
      | some (cs, r) => some (String.ofList cs, r)
      | none => none
  | _ => none

/-! ## Values -/

/-- Reject objects with duplicate keys. -/
def checkObj (kvs : List KV) : Option (List KV) :=
  if (kvs.map KV.key).Nodup then some kvs else none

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

/-- Run the parser with explicit fuel, accepting only a complete document. -/
def parseWithFuel (fuel : Nat) (cs : List Char) : Option Json :=
  match parseValue fuel cs with
  | some (j, []) => some j
  | _ => none

/-- Parse a canonical JSON document.  The fuel is a safe linear bound on the
input size. -/
def parse (s : String) : Option Json :=
  parseWithFuel (1000 * s.toList.length + 10000000) s.toList

/-- Parse a canonical JSON document from a list of characters. -/
def parseChars (cs : List Char) : Option Json :=
  parseWithFuel (1000 * cs.length + 10000000) cs

end LeanJson
