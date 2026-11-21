/-
  Strict JSON: canonical syntax tree and canonical renderer.

  The renderer emits a whitespace-free, canonical serialization.  The parser
  (see `LeanJson.Parser`) accepts exactly the strings produced by the renderer,
  so `render` and `parse` form a bijection between well-formed `Json` values
  and canonical JSON texts.
-/
import Init

namespace LeanJson

/-- For code points below the UTF-16 surrogate range (`n < 0xD800`), `Char.ofNat`
is the identity on code points. -/
theorem Char.toNat_ofNat_of_lt (n : Nat) (h : n < 0xd800) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left (Or.inl h)]
  rfl

/-! ## Digits and canonical natural literals -/

/-- A decimal digit, represented as a value in `0..9`. -/
structure Digit where
  val : Fin 10
deriving DecidableEq, Repr

namespace Digit

/-- The character `'0' + n`. -/
def toChar (d : Digit) : Char :=
  Char.ofNat (0x30 + d.val.val)

/-- Decode a decimal digit, if possible. -/
def ofChar? (c : Char) : Option Digit :=
  if h : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
    some ⟨⟨c.toNat - 0x30, by omega⟩⟩
  else
    none

@[simp] theorem ofChar_toChar (d : Digit) : ofChar? (toChar d) = some d := by
  unfold ofChar? toChar
  have hval : d.val.val < 10 := d.val.isLt
  have hnat : (Char.ofNat (0x30 + d.val.val)).toNat = 0x30 + d.val.val :=
    Char.toNat_ofNat_of_lt _ (by omega)
  have h₁ : 0x30 ≤ 0x30 + d.val.val := Nat.le_add_right _ _
  have h₂ : 0x30 + d.val.val ≤ 0x39 := by omega
  rw [dite_eq_left (by omega)]
  simp [hnat]

end Digit

/--
A canonical natural-number literal: either the single digit `0`, or a
non-zero leading digit followed by arbitrary digits.  This rules out leading
zeroes such as `01`.
-/
inductive NatLit where
  | zero : NatLit
  | nonzero (first : Fin 9) (rest : List Digit) : NatLit
deriving DecidableEq, Repr

namespace NatLit

/-- Digits of a canonical natural literal. -/
def chars : NatLit → List Char
  | .zero => ['0']
  | .nonzero first rest => Digit.toChar ⟨first.val + 1, by omega⟩ :: rest.map Digit.toChar

end NatLit

/-! ## Numbers -/

/-- A non-empty fractional part (the digits after `.`). -/
structure Frac where
  first : Digit
  rest : List Digit
deriving DecidableEq, Repr

namespace Frac

def chars (f : Frac) : List Char :=
  '.' :: f.first.toChar :: f.rest.map Digit.toChar

end Frac

/--
A canonical JSON number.  We preserve the literal spelling (rather than
normalising to a mathematical value), which is what makes the printer/parser
round-trip exact.  Canonicality means:

* optional leading `-`;
* the integer part is a canonical `NatLit`;
* an optional fractional part with at least one digit;
* an optional exponent of the form `e`, optional `-`, then a canonical
  `NatLit` (so no `+`, no leading zeroes, no uppercase `E`).
-/
structure Num where
  neg : Bool
  intPart : NatLit
  frac : Option Frac
  exp : Option (Bool × NatLit)
deriving DecidableEq, Repr

/-- The characters contributed by an optional fractional part. -/
def fracChars : Option Frac → List Char
  | none => []
  | some f => f.chars

/-- The characters contributed by an optional exponent. -/
def expChars : Option (Bool × NatLit) → List Char
  | none => []
  | some (neg, e) => 'e' :: (if neg then ['-'] else []) ++ e.chars

namespace Num

def chars (n : Num) : List Char :=
  (if n.neg then ['-'] else []) ++
  n.intPart.chars ++
  fracChars n.frac ++
  expChars n.exp

end Num

/-! ## Strings and canonical escaping -/

/-- Uppercase hexadecimal digit for a value in `0..15`. -/
def hexChar (n : Fin 16) : Char :=
  if n.val < 10 then
    Char.ofNat (0x30 + n.val)
  else
    Char.ofNat (0x37 + n.val)

/-- Decode an uppercase hexadecimal digit. -/
def hexVal? (c : Char) : Option (Fin 16) :=
  if h : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
    some ⟨c.toNat - 0x30, by omega⟩
  else if h : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46 then
    some ⟨c.toNat - 0x37, by omega⟩
  else
    none

@[simp] theorem hexVal_hexChar (n : Fin 16) : hexVal? (hexChar n) = some n := by
  unfold hexVal? hexChar
  split <;> rename_i hn
  · have hnat : (Char.ofNat (0x30 + n.val)).toNat = 0x30 + n.val :=
      Char.toNat_ofNat_of_lt _ (by omega)
    have hn' : 0x30 + n.val ≤ 0x39 := by omega
    rw [dite_eq_left (by omega)]
    simp [hnat]
  · have h1nat : (Char.ofNat (0x37 + n.val)).toNat = 0x37 + n.val :=
      Char.toNat_ofNat_of_lt _ (by omega)
    have h : ¬ (0x30 ≤ 0x37 + n.val ∧ 0x37 + n.val ≤ 0x39) := by omega
    simp only [h1nat]
    rw [dite_eq_right h]
    rw [dite_eq_left (by omega)]
    simp

/-- The canonical escape of one character. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then
    ['\\', '"']
  else if c = '\\' then
    ['\\', '\\']
  else if c.toNat < 0x20 then
    ['\\', 'u', '0', '0',
      hexChar ⟨c.toNat / 16 % 16, by omega⟩,
      hexChar ⟨c.toNat % 16, by omega⟩]
  else
    [c]

/-- Escape a list of characters. -/
def escapeChars : List Char → List Char
  | [] => []
  | c :: cs => escapeChar c ++ escapeChars cs

/-- Canonical encoding of a JSON string (including the surrounding quotes). -/
def encodeString (s : String) : List Char :=
  '"' :: (escapeChars s.toList ++ ['"'])

/-! ## JSON values -/

mutual
  /-- JSON abstract syntax.  Objects preserve insertion order. -/
  inductive Json where
    | null : Json
    | bool (b : Bool) : Json
    | num (n : Num) : Json
    | str (s : String) : Json
    | arr (xs : List Json) : Json
    | obj (kvs : List KV) : Json

  /-- An object member. -/
  inductive KV where
    | mk (key : String) (value : Json) : KV
end

namespace KV

def key : KV → String
  | .mk k _ => k

def value : KV → Json
  | .mk _ v => v

end KV

/-- Well-formedness: object keys are unique (at every level). -/
def Json.WF : Json → Prop
  | .null => True
  | .bool _ => True
  | .num _ => True
  | .str _ => True
  | .arr xs => ∀ x ∈ xs, Json.WF x
  | .obj kvs => (kvs.map KV.key).Nodup ∧ ∀ m ∈ kvs, Json.WF (KV.value m)
termination_by j => sizeOf j
decreasing_by
  all_goals simp_wf
  · have h := List.sizeOf_lt_of_mem (by assumption); omega
  · have h₁ : sizeOf m.value < sizeOf m := by cases m; simp [KV.value]; omega
    have h₂ := List.sizeOf_lt_of_mem (by assumption)
    omega

/-! ## Canonical rendering -/

mutual
  def elemsChars : List Json → List Char
    | [] => []
    | [x] => Json.chars x
    | x :: y :: xs => Json.chars x ++ ',' :: elemsChars (y :: xs)
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def membersChars : List KV → List Char
    | [] => []
    | [m] => KV.chars m
    | m :: n :: ms => KV.chars m ++ ',' :: membersChars (n :: ms)
  termination_by ms => sizeOf ms
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def Json.chars : Json → List Char
    | .null => ['n', 'u', 'l', 'l']
    | .bool true => ['t', 'r', 'u', 'e']
    | .bool false => ['f', 'a', 'l', 's', 'e']
    | .num n => n.chars
    | .str s => encodeString s
    | .arr xs => '[' :: elemsChars xs ++ [']']
    | .obj kvs => '{' :: membersChars kvs ++ ['}']
  termination_by j => sizeOf j
  decreasing_by
    all_goals simp_wf
    all_goals omega

  def KV.chars : KV → List Char
    | .mk k v => encodeString k ++ ':' :: Json.chars v
  termination_by m => sizeOf m
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

/-- Canonical rendering as a string. -/
def Json.render (j : Json) : String :=
  String.ofList j.chars

/-- Canonical rendering of an object member. -/
def KV.render (m : KV) : String :=
  String.ofList m.chars

/-- Canonical rendering of a number. -/
def Num.render (n : Num) : String :=
  String.ofList n.chars

instance : ToString Json := ⟨Json.render⟩
instance : Repr Json := ⟨fun j _ => j.render⟩
instance : ToString KV := ⟨KV.render⟩
instance : Repr KV := ⟨fun m _ => KV.render m⟩
instance : ToString Num := ⟨Num.render⟩

/-! ## Fuel for the parser -/

/-- Fuel given to the public parser for an input of length `n`.  The bound is
linear in the input length; see `fuel_bound` for the proof that it is
sufficient for every rendered value. -/
def parseFuel (n : Nat) : Nat := 4 * n + 20

mutual
  /-- Fuel sufficient to parse a value. -/
  def Json.fuel : Json → Nat
    | .arr xs => elemsFuel xs + 1
    | .obj kvs => membersFuel kvs + 1
    | _ => 2
  termination_by j => sizeOf j
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Fuel sufficient to parse the remaining array elements. -/
  def elemsFuel : List Json → Nat
    | [] => 1
    | x :: xs => max (Json.fuel x) (elemsFuel xs) + 2
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- Fuel sufficient to parse the remaining object members. -/
  def membersFuel : List KV → Nat
    | [] => 1
    | .mk _ v :: ms => max (Json.fuel v) (membersFuel ms) + 2
  termination_by ms => sizeOf ms
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

end LeanJson
