/-
  A canonicaliser for arbitrary RFC 8259 JSON text.

  The *verified* core of this library (`LeanJson.Basic` … `LeanJson.Soundness`)
  defines the canonical form and proves that the parser accepts exactly the
  canonical texts.  This module adds an executable front-end that reads any
  RFC 8259 document (insignificant whitespace, any number spelling, any string
  escapes, unsorted or duplicated member names) and produces its JSON
  Canonical Form, as specified by
  <https://gibson042.github.io/canonicaljson-spec/>.

  This front-end is deliberately thin and is not part of the machine-checked
  development: its result is re-validated with the verified `wfB` predicate, so
  whatever it returns is guaranteed to be the canonical rendering of a
  well-formed value.  Numeric normalisation, escape minimisation, surrogate
  handling and member re-ordering follow the specification and are exercised
  by the test suite in `LeanJson.Tests`.

  Duplicate member names are resolved by keeping the *last* occurrence, the
  usual convention for JSON objects.
-/
import LeanJson.Basic

namespace LeanJson

/-! ## Whitespace -/

def isJsonWs (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\r'

def skipWs : List Char → List Char
  | c :: cs => if isJsonWs c then skipWs cs else c :: cs
  | [] => []

/-! ## Hex digits -/

/-- Decode a hexadecimal digit in either case. -/
def hexAny? (c : Char) : Option Nat :=
  if 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
    some (c.toNat - 0x30)
  else if 0x61 ≤ c.toNat ∧ c.toNat ≤ 0x66 then
    some (c.toNat - 0x57)
  else if 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46 then
    some (c.toNat - 0x37)
  else
    none

def parseHex4 : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest =>
      match hexAny? a, hexAny? b, hexAny? c, hexAny? d with
      | some x₁, some x₂, some x₃, some x₄ =>
          some (x₁ * 0x1000 + x₂ * 0x100 + x₃ * 0x10 + x₄, rest)
      | _, _, _, _ => none
  | _ => none

/-! ## Strings -/

/-- Parse an arbitrary JSON string (after the opening quote), decoding escapes
and combining UTF-16 surrogate pairs while preserving lone surrogates. -/
def parseGStringChars : Nat → List Char → Option (JStr × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
      match cs with
      | [] => none
      | '"' :: rest => some ([], rest)
      | '\\' :: '"' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x22 :: s, r)
          | none => none
      | '\\' :: '\\' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x5C :: s, r)
          | none => none
      | '\\' :: '/' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x2F :: s, r)
          | none => none
      | '\\' :: 'b' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x08 :: s, r)
          | none => none
      | '\\' :: 'f' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x0C :: s, r)
          | none => none
      | '\\' :: 'n' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x0A :: s, r)
          | none => none
      | '\\' :: 'r' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x0D :: s, r)
          | none => none
      | '\\' :: 't' :: rest =>
          match parseGStringChars fuel rest with
          | some (s, r) => some (0x09 :: s, r)
          | none => none
      | '\\' :: 'u' :: rest =>
          match parseHex4 rest with
          | none => none
          | some (n, rest') =>
              if 0xD800 ≤ n ∧ n ≤ 0xDBFF then
                match rest' with
                | '\\' :: 'u' :: rest'' =>
                    match parseHex4 rest'' with
                    | some (m, rest''') =>
                        if 0xDC00 ≤ m ∧ m ≤ 0xDFFF then
                          match parseGStringChars fuel rest''' with
                          | some (s, r) =>
                              some ((0x10000 + ((n - 0xD800) * 0x400 + (m - 0xDC00))) :: s, r)
                          | none => none
                        else
                          match parseGStringChars fuel rest' with
                          | some (s, r) => some (n :: s, r)
                          | none => none
                    | none => none
                | _ =>
                    match parseGStringChars fuel rest' with
                    | some (s, r) => some (n :: s, r)
                    | none => none
              else
                match parseGStringChars fuel rest' with
                | some (s, r) => some (n :: s, r)
                | none => none
      | '\\' :: _ => none
      | c :: rest =>
          if c.toNat < 0x20 then
            none
          else
            match parseGStringChars fuel rest with
            | some (s, r) => some (c.toNat :: s, r)
            | none => none

/-- Parse an arbitrary JSON string literal. -/
def parseGString (fuel : Nat) : List Char → Option (JStr × List Char)
  | '"' :: rest =>
      match parseGStringChars fuel rest with
      | some (s, r) => some (s, r)
      | none => none
  | _ => none

/-! ## Numbers -/

def digitsList : List Char → List Digit × List Char
  | c :: cs =>
      match Digit.ofChar? c with
      | some d =>
          let (ds, rest) := digitsList cs
          (d :: ds, rest)
      | none => ([], c :: cs)
  | [] => ([], [])

def zerosDigits : Nat → List Digit
  | 0 => []
  | n + 1 => Digit.zero :: zerosDigits n

/-- Number of trailing zero digits. -/
def trailZeroCount : List Digit → Nat
  | ds =>
      let rec go : List Digit → Nat → Nat
        | [], z => z
        | d :: ds, z => go ds (if d = Digit.zero then z + 1 else 0)
      go ds 0

def stripLeadZeros : List Digit → List Digit
  | d :: ds => if d = Digit.zero then stripLeadZeros ds else d :: ds
  | [] => []

/-- Digits of a natural number, most significant first. -/
def natToDigits (n : Nat) : List Digit :=
  if h : n < 10 then
    [⟨⟨n, h⟩⟩]
  else
    natToDigits (n / 10) ++ [⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩⟩]
termination_by n
decreasing_by omega

/-- A canonical `NatLit` for a natural number. -/
def natLitOfNat (n : Nat) : NatLit :=
  if _h : n = 0 then
    .zero
  else
    match natToDigits n with
    | [] => .zero
    | d :: ds =>
        .nonzero ⟨if d.val.val = 0 then 0 else d.val.val - 1, by
          have := d.val.isLt; split <;> omega⟩ ds

/-- Build a `NatLit` from a nonzero digit list (whose head is nonzero). -/
def natLitOfDigits : List Digit → NatLit
  | [] => .zero
  | d :: ds =>
      .nonzero ⟨if d.val.val = 0 then 0 else d.val.val - 1, by
        have := d.val.isLt; split <;> omega⟩ ds

def digitsValue (ds : List Digit) : Nat :=
  ds.foldl (fun acc d => acc * 10 + d.val.val) 0

/-- Parse an arbitrary JSON number and normalise it to the canonical shape. -/
def parseGNum (cs : List Char) : Option (Num × List Char) :=
  let (neg, cs) :=
    match cs with
    | '-' :: rest => (true, rest)
    | _ => (false, cs)
  match cs with
  | [] => none
  | c :: rest =>
      match Digit.ofChar? c with
      | none => none
      | some d =>
          let (intRest, rest1) := digitsList rest
          let intDigits := d :: intRest
          let (fracDigits, rest2) :=
            match rest1 with
            | '.' :: r =>
                match r with
                | c' :: _ =>
                    match Digit.ofChar? c' with
                    | some _ => digitsList r
                    | none => ([], rest1)
                | [] => ([], rest1)
            | _ => ([], rest1)
          let (expNeg, expMagDigits, rest3) :=
            match rest2 with
            | 'e' :: r | 'E' :: r =>
                let (eneg, r) :=
                  match r with
                  | '+' :: r' => (false, r')
                  | '-' :: r' => (true, r')
                  | _ => (false, r)
                match r with
                | c' :: _ =>
                    match Digit.ofChar? c' with
                    | some _ =>
                        let (ds, r') := digitsList r
                        (eneg, ds, r')
                    | none => (false, [], rest2)
                | [] => (false, [], rest2)
            | _ => (false, [], rest2)
          -- 0 must not be negative
          let allDigits := intDigits ++ fracDigits
          let stripped := stripLeadZeros allDigits
          if stripped = [] then
            some (.int false .zero, rest3)
          else
            let z := trailZeroCount stripped
            let sig := stripped.take (stripped.length - z)
            let fracLen : Int := Int.ofNat fracDigits.length
            let expVal : Int :=
              (if expNeg then -(Int.ofNat (digitsValue expMagDigits))
               else Int.ofNat (digitsValue expMagDigits))
            let k : Int := expVal - fracLen + Int.ofNat z
            if 0 ≤ k then
              let extra := zerosDigits k.toNat
              match sig with
              | [] => some (.int false .zero, rest3)
              | d :: ds =>
                  some (.int neg (natLitOfDigits (d :: (ds ++ extra))), rest3)
            else
              let m : Int := Int.ofNat sig.length
              let e : Int := k + m - 1
              let expNeg' := decide (e < 0)
              let expMag' := natLitOfNat e.natAbs
              let frac :=
                match sig with
                | [] => [Digit.zero]
                | _ :: ds => if ds = [] then [Digit.zero] else ds
              match sig with
              | [] => some (.int false .zero, rest3)
              | d :: _ =>
                  some (.dec neg ⟨if d.val.val = 0 then 0 else d.val.val - 1, by
                    have := d.val.isLt; split <;> omega⟩ frac expNeg' expMag', rest3)

/-! ## Values -/

def keyEq (a b : JStr) : Bool := a == b

/-- Keep the last occurrence of each member name. -/
def dedupKVs : List KV → List KV
  | [] => []
  | m :: ms =>
      let rest := dedupKVs ms
      if rest.any (fun n => keyEq n.key m.key) then rest else m :: rest

/-- Insert a member into a key-sorted list. -/
def insertKV (m : KV) : List KV → List KV
  | [] => [m]
  | n :: ns => if strLtGo m.key n.key then m :: n :: ns else n :: insertKV m ns

def sortKVs (kvs : List KV) : List KV :=
  kvs.foldr (fun m acc => insertKV m acc) []

/-- Canonicalise a parsed object: last-wins on duplicate names, then sort. -/
def canonicalObj (kvs : List KV) : Json :=
  .obj (sortKVs (dedupKVs kvs))

mutual
  def parseGValue : Nat → List Char → Option (Json × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        let cs := skipWs cs
        match cs with
        | [] => none
        | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
        | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
        | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
        | '"' :: _ =>
            match parseGString fuel cs with
            | some (s, rest) => some (.str s, rest)
            | none => none
        | '[' :: rest =>
            match parseGElems fuel (skipWs rest) with
            | some (xs, rest') => some (.arr xs, rest')
            | none => none
        | '{' :: rest =>
            match parseGMembers fuel (skipWs rest) with
            | some (kvs, rest') => some (canonicalObj kvs, rest')
            | none => none
        | '-' :: _ =>
            match parseGNum cs with
            | some (n, rest) => some (.num n, rest)
            | none => none
        | c :: _ =>
            if 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
              match parseGNum cs with
              | some (n, rest) => some (.num n, rest)
              | none => none
            else
              none

  def parseGElems : Nat → List Char → Option (List Json × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        let cs := skipWs cs
        match cs with
        | ']' :: rest => some ([], rest)
        | _ =>
            match parseGValue fuel cs with
            | some (x, rest) =>
                let rest := skipWs rest
                match rest with
                | ']' :: rest' => some ([x], rest')
                | ',' :: rest' =>
                    match parseGElems fuel (skipWs rest') with
                    | some (xs, rest'') => some (x :: xs, rest'')
                    | none => none
                | _ => none
            | none => none

  def parseGMembers : Nat → List Char → Option (List KV × List Char)
    | 0, _ => none
    | fuel + 1, cs =>
        let cs := skipWs cs
        match cs with
        | '}' :: rest => some ([], rest)
        | _ =>
            match parseGString fuel cs with
            | some (k, rest1) =>
                let rest1 := skipWs rest1
                match rest1 with
                | ':' :: rest2 =>
                    match parseGValue fuel (skipWs rest2) with
                    | some (v, rest3) =>
                        let rest3 := skipWs rest3
                        match rest3 with
                        | '}' :: rest' => some ([.mk k v], rest')
                        | ',' :: rest' =>
                            match parseGMembers fuel (skipWs rest') with
                            | some (ms, rest'') => some (.mk k v :: ms, rest'')
                            | none => none
                        | _ => none
                    | none => none
                | _ => none
            | none => none
end

/-- Canonicalise an arbitrary JSON document. -/
def canonicalize (s : String) : Option String :=
  let cs := skipWs s.toList
  match parseGValue (4 * cs.length + 20) cs with
  | some (j, rest) =>
      if skipWs rest = [] ∧ wfB j then some (Json.render j) else none
  | none => none

/-- Canonicalise arbitrary JSON text, failing on invalid input. -/
def canonicalizeString (s : String) : Except String String :=
  match canonicalize s with
  | some t => .ok t
  | none => .error "invalid JSON"

end LeanJson
