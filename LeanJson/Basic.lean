/-
  Canonical JSON: syntax tree and canonical renderer.

  This follows the JSON Canonical Form specification
  <https://gibson042.github.io/canonicaljson-spec/>:

  * no insignificant whitespace;
  * object members ordered lexicographically by the UCS code points of their
    names;
  * integers (numbers with a zero-valued fractional part) written in plain
    decimal, without a leading minus sign for zero, without a decimal point,
    without an exponent and without insignificant leading zeroes;
  * non-integers written in exponential notation with a nonzero single-digit
    significand integer part, a nonempty significand fractional part, no
    trailing zeroes in that fractional part (other than a ``.0`` required to
    satisfy the previous point), a capital ``E``, no plus sign and no
    insignificant leading zeroes in the exponent;
  * strings in minimal-length UTF-8, using the two-character escapes
    ``\b \t \n \f \r \" \\`` where possible, six-character uppercase
    ``\u00xx`` escapes for the remaining C0 controls, and ``\uDxxx`` escapes
    for lone surrogates; every other code point is emitted raw.

  Because lone surrogates must survive canonicalisation (they are escaped
  rather than dropped), strings are sequences of Unicode code points
  (`JStr = List Nat`) rather than Lean `String`s, which cannot represent
  surrogate code points.

  The parser (see `LeanJson.Parser`) accepts exactly the texts produced by the
  renderer, so `render` and `parse` form a bijection between well-formed `Json`
  values and canonical JSON texts.
-/
import Init

namespace LeanJson

/-- Every Lean `Char` is a Unicode scalar value, hence below `U+110000`. -/
theorem Char.toNat_lt (c : Char) : c.toNat < 0x110000 := by
  have h := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at h
  show c.val.toNat < 0x110000
  omega

/-! ## Code points and strings -/

/-- A string is a sequence of Unicode code points.  Surrogates (`0xD800` to
`0xDFFF`) are representable so that lone surrogates in JSON `\u` escapes can be
preserved faithfully. -/
abbrev JStr := List Nat

namespace JStr

/-- Well-formed strings: every code point is at most `U+10FFFF`.  Surrogates
are allowed; they are always escaped by the renderer. -/
def WF (s : JStr) : Prop := ∀ c ∈ s, c < 0x110000

theorem WF.nil : WF [] := by simp [WF]

theorem WF.cons {c : Nat} {s : JStr} (hc : c < 0x110000) (hs : WF s) : WF (c :: s) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hc
  · exact hs x hx

/-- Computable well-formedness check for code-point sequences. -/
def wfB (s : JStr) : Bool := s.all (fun c => decide (c < 0x110000))

/-- Decode a Lean `String` into a code-point sequence. -/
def ofString (s : String) : JStr := s.toList.map Char.toNat

theorem ofString_wf (s : String) : WF (ofString s) := by
  intro c hc
  simp only [ofString, List.mem_map] at hc
  obtain ⟨ch, -, rfl⟩ := hc
  exact Char.toNat_lt ch

/-- Encode a code-point sequence as a Lean `String`.  Code points that Lean
cannot represent (surrogates) become `U+0000`; use this only on strings known
to contain no lone surrogates. -/
def toString (s : JStr) : String := String.ofList (s.map Char.ofNat)

end JStr

/-- Code points in the UTF-16 surrogate range. -/
def isSurrogate (c : Nat) : Bool := decide (0xD800 ≤ c ∧ c ≤ 0xDFFF)

/-- `Char.ofNat` round-trips on valid Unicode scalar values. -/
theorem Char.toNat_ofNat_isValid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  unfold Char.ofNat
  rw [dite_eq_left h]
  simp [Char.ofNatAux, Char.toNat, UInt32.toNat_ofNatLT]

/-! ## Digits -/

/-- A decimal digit, represented as a value in `0..9`. -/
structure Digit where
  val : Fin 10
deriving DecidableEq, Repr

namespace Digit

/-- The digit `0`. -/
def zero : Digit := ⟨0, by omega⟩

/-- The character `'0' + n`. -/
def toChar (d : Digit) : Char :=
  Char.ofNat (0x30 + d.val.val)

/-- Decode a decimal digit, if possible. -/
def ofChar? (c : Char) : Option Digit :=
  if _h : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
    some ⟨⟨c.toNat - 0x30, by omega⟩⟩
  else
    none

@[simp] theorem ofChar_toChar (d : Digit) : ofChar? (toChar d) = some d := by
  unfold ofChar? toChar
  have hval : d.val.val < 10 := d.val.isLt
  have hnat : (Char.ofNat (0x30 + d.val.val)).toNat = 0x30 + d.val.val :=
    Char.toNat_ofNat_isValid (by omega)
  rw [dite_eq_left (by omega)]
  simp [hnat]

theorem toChar_toNat (d : Digit) : (toChar d).toNat = 0x30 + d.val.val :=
  Char.toNat_ofNat_isValid (by have := d.val.isLt; omega)

/-- The numeric value of a digit. -/
def toNat (d : Digit) : Nat := d.val.val

end Digit

/-- A canonical natural-number literal: either the single digit `0`, or a
non-zero leading digit followed by arbitrary digits.  This rules out leading
zeroes such as `01`. -/
inductive NatLit where
  | zero : NatLit
  | nonzero (first : Fin 9) (rest : List Digit) : NatLit
deriving DecidableEq, Repr

namespace NatLit

/-- The leading character of a nonzero literal. -/
def firstChar (first : Fin 9) : Char := Digit.toChar ⟨first.val + 1, by omega⟩

/-- Characters of a nonzero literal's digits. -/
def digitChars (first : Fin 9) (rest : List Digit) : List Char :=
  firstChar first :: rest.map Digit.toChar

/-- Digits of a canonical natural literal. -/
def chars : NatLit → List Char
  | .zero => ['0']
  | .nonzero first rest => digitChars first rest

/-- The represented natural number. -/
def val : NatLit → Nat
  | .zero => 0
  | .nonzero first rest =>
      rest.foldl (fun acc d => acc * 10 + d.toNat) (first.val + 1)

/-- Append a digit to the canonical digits of a literal. -/
def snocDigit (l : NatLit) (d : Digit) : NatLit :=
  match l with
  | .zero => .nonzero ⟨0, by omega⟩ [d]
  | .nonzero first rest => .nonzero first (rest ++ [d])

theorem val_snocDigit (l : NatLit) (hl : l ≠ .zero) (d : Digit) :
    (snocDigit l d).val = l.val * 10 + d.toNat := by
  cases l with
  | zero => exact absurd rfl hl
  | nonzero first rest =>
      simp [snocDigit, NatLit.val, List.foldl_append]

theorem snocDigit_ne_zero (l : NatLit) (hl : l ≠ .zero) (d : Digit) :
    snocDigit l d ≠ .zero := by
  cases l with
  | zero => exact absurd rfl hl
  | nonzero first rest => simp [snocDigit]

/-- Canonical literal for a nonzero natural number. -/
def ofNatAux (n : Nat) (_h : n ≠ 0) : NatLit :=
  if hlt : n < 10 then
    .nonzero ⟨n - 1, by omega⟩ []
  else
    snocDigit (ofNatAux (n / 10) (by omega)) ⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩⟩
termination_by n
decreasing_by omega

theorem ofNatAux_spec : ∀ (n : Nat) (h : n ≠ 0),
    (ofNatAux n h).val = n ∧ ofNatAux n h ≠ .zero := by
  intro n h
  induction n, h using ofNatAux.induct with
  | case1 n h hlt =>
      have hn : 1 ≤ n := Nat.pos_of_ne_zero h
      constructor
      · rw [ofNatAux.eq_1, dite_eq_left hlt]
        simp [NatLit.val]
        omega
      · rw [ofNatAux.eq_1, dite_eq_left hlt]
        simp
  | case2 n h hge ih =>
      obtain ⟨ihval, ihne⟩ := ih
      have hrec : ofNatAux n h =
          snocDigit (ofNatAux (n / 10) (by omega))
            ⟨⟨n % 10, Nat.mod_lt _ (by decide)⟩⟩ := by
        rw [ofNatAux.eq_1, dite_eq_right hge]
      constructor
      · rw [hrec, val_snocDigit _ ihne]
        simp only [Digit.toNat]
        omega
      · rw [hrec]
        exact snocDigit_ne_zero _ ihne _

/-- Canonical literal for a natural number. -/
def ofNat (n : Nat) : NatLit :=
  if _h : n = 0 then .zero else ofNatAux n _h

theorem ofNat_val (n : Nat) : (ofNat n).val = n := by
  by_cases h : n = 0
  · simp [ofNat, h, NatLit.val]
  · simp [ofNat, h, (ofNatAux_spec n h).1]

theorem ofNat_ne_zero (n : Nat) (h : n ≠ 0) : ofNat n ≠ .zero := by
  simp [ofNat, h]
  exact (ofNatAux_spec n h).2

end NatLit

/-- Uppercase hexadecimal digit for a value in `0..15`. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (0x30 + n) else Char.ofNat (0x37 + n)

/-- Decode an uppercase hexadecimal digit. -/
def hexVal? (c : Char) : Option Nat :=
  if _h : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 then
    some (c.toNat - 0x30)
  else if _h : 0x41 ≤ c.toNat ∧ c.toNat ≤ 0x46 then
    some (c.toNat - 0x37)
  else
    none

theorem hexVal_hexDigit (n : Nat) (h : n < 16) : hexVal? (hexDigit n) = some n := by
  unfold hexVal? hexDigit
  by_cases hn : n < 10
  · rw [ite_eq_left hn]
    have hnat : (Char.ofNat (0x30 + n)).toNat = 0x30 + n :=
      Char.toNat_ofNat_isValid (by omega)
    rw [dite_eq_left (by omega)]
    simp [hnat]
  · rw [ite_eq_right hn]
    have hnat : (Char.ofNat (0x37 + n)).toNat = 0x37 + n :=
      Char.toNat_ofNat_isValid (by omega)
    have hnot : ¬ (0x30 ≤ 0x37 + n ∧ 0x37 + n ≤ 0x39) := by omega
    simp only [hnat]
    rw [dite_eq_right hnot, dite_eq_left (by omega)]
    simp

/-! ## Numbers

A canonical number is either an integer or a non-integer:

* an integer is a Lean `Int` (arbitrary precision, and with no `-0`), rendered
  as plain decimal digits, e.g. `0`, `-12`, `100000`;
* a non-integer is stored in the exact shape of its canonical text: an
  optional `-`, a single nonzero significand digit, `.`, a nonempty string of
  significand fractional digits, `E`, an optional `-`, and a canonical natural
  exponent, e.g. `1.0E-1`, `1.01E1`, `-1.5E0`.

Exponents may be negative and are always present for non-integers (`E0`
included); integers never carry an exponent. -/

inductive Num where
  /-- An integer.  Lean's `Int` is arbitrary precision and has no `-0`, so
  every `Int` is already in canonical form. -/
  | int (n : Int) : Num
  /-- A non-integer in canonical exponential notation. -/
  | dec (neg : Bool) (first : Fin 9) (rest : List Digit) (expNeg : Bool) (expMag : NatLit) : Num
deriving DecidableEq, Repr

namespace Num

/-- Canonicality of a number.  Integers are canonical by construction.

* The significand fractional part is nonempty.
* It has no trailing zero, except for the single `0` of a `.0` significand.
* A `.0` significand denotes an integer `d·10^e`, so its exponent must be
  negative (otherwise the number would be written as an integer).
* A nonnegative exponent is only allowed when it leaves a fractional part;
  equivalently `expMag < rest.length`.
* A negative exponent has a nonzero magnitude (the canonical spelling of an
  exponent zero is `0`, never `-0`).

Together with the `NatLit` invariants this makes the canonical shape unique for
each value. -/
def WF : Num → Prop
  | .int _ => True
  | .dec _ _ rest expNeg expMag =>
      rest ≠ [] ∧
      (rest.getLast? = some Digit.zero → rest = [Digit.zero]) ∧
      (rest = [Digit.zero] → expNeg = true) ∧
      (expNeg = false → expMag.val < rest.length) ∧
      (expNeg = true → expMag ≠ .zero)

/-- Sign characters of a number. -/
def signChars (b : Bool) : List Char := if b then ['-'] else []

/-- Fractional (significand) digits. -/
def fracChars (rest : List Digit) : List Char := rest.map Digit.toChar

/-- Significand characters of a non-integer: `d.ddd`. -/
def sigChars (first : Fin 9) (rest : List Digit) : List Char :=
  NatLit.firstChar first :: '.' :: fracChars rest

/-- Exponent characters of a non-integer: `E`, optional `-`, canonical digits. -/
def expChars (expNeg : Bool) (expMag : NatLit) : List Char :=
  ['E'] ++ signChars expNeg ++ expMag.chars

/-- `Num.WF` is decidable, constructor by constructor. -/
def wfDecidable (n : Num) : Decidable n.WF := by
  cases n with
  | int _ =>
      show Decidable True
      infer_instance
  | dec neg first rest expNeg expMag =>
      show Decidable (rest ≠ [] ∧
        (rest.getLast? = some Digit.zero → rest = [Digit.zero]) ∧
        (rest = [Digit.zero] → expNeg = true) ∧
        (expNeg = false → expMag.val < rest.length) ∧
        (expNeg = true → expMag ≠ .zero))
      infer_instance

instance : DecidablePred Num.WF := wfDecidable

/-- Computable canonicality check for numbers. -/
def wfB (n : Num) : Bool := decide n.WF

/-- Canonical characters of an integer. -/
def intChars (n : Int) : List Char :=
  (if n < 0 then ['-'] else []) ++ (NatLit.ofNat n.natAbs).chars

/-- Canonical rendering of a number (without any surrounding whitespace). -/
def chars : Num → List Char
  | .int n => intChars n
  | .dec neg first rest expNeg expMag =>
      signChars neg ++ sigChars first rest ++ expChars expNeg expMag

end Num

/-! ## Canonical string escaping -/

/-- The canonical escape of one code point. -/
def escapeCp (c : Nat) : List Char :=
  if c = 0x22 then ['\\', '"']
  else if c = 0x5C then ['\\', '\\']
  else if c = 0x08 then ['\\', 'b']
  else if c = 0x09 then ['\\', 't']
  else if c = 0x0A then ['\\', 'n']
  else if c = 0x0C then ['\\', 'f']
  else if c = 0x0D then ['\\', 'r']
  else if c < 0x20 ∨ (0xD800 ≤ c ∧ c ≤ 0xDFFF) then
    ['\\', 'u', hexDigit (c / 0x1000 % 16), hexDigit (c / 0x100 % 16),
      hexDigit (c / 0x10 % 16), hexDigit (c % 16)]
  else [Char.ofNat c]

/-- Canonical escaping of a sequence of code points. -/
def escapeChars : JStr → List Char
  | [] => []
  | c :: cs => escapeCp c ++ escapeChars cs

/-- Canonical encoding of a JSON string (including the surrounding quotes). -/
def encodeString (s : JStr) : List Char := '"' :: (escapeChars s ++ ['"'])

/-! ## Canonical object key order

Object members are stored in strictly increasing order of their keys, compared
lexicographically by Unicode code point, exactly as the specification requires.
The order is a strict total order, so the canonical arrangement is unique. -/

/-- Lexicographic comparison of code-point sequences. -/
def strLtGo : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true
      else if b < a then false
      else strLtGo as bs

theorem strLtGo_irrefl : ∀ (l : List Nat), strLtGo l l = false := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [strLtGo]
      rw [ite_eq_right (show ¬ a < a by omega)]
      rw [ite_eq_right (show ¬ a < a by omega)]
      exact ih

/-- Characterisation of the head comparison. -/
theorem strLtGo_cons_iff (a b : Nat) (as bs : List Nat) :
    strLtGo (a :: as) (b :: bs) = true ↔
      a < b ∨ (a = b ∧ strLtGo as bs = true) := by
  simp only [strLtGo]
  by_cases h1 : a < b
  · rw [ite_eq_left h1]
    exact ⟨fun _ => Or.inl h1, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : b < a
    · rw [ite_eq_left h2]
      exact ⟨fun h => absurd h (by simp), fun h => by
        rcases h with h | ⟨he, _⟩
        · omega
        · omega⟩
    · rw [ite_eq_right h2]
      exact ⟨fun h => Or.inr ⟨by omega, h⟩, fun h => by
        rcases h with h | ⟨he, h⟩
        · omega
        · exact h⟩

/-- The order is total on distinct sequences. -/
theorem strLtGo_total : ∀ (a b : List Nat), a ≠ b →
    strLtGo a b = true ∨ strLtGo b a = true := by
  intro a
  induction a with
  | nil =>
      intro b hne
      cases b with
      | nil => exact absurd rfl hne
      | cons b bs => exact Or.inl rfl
  | cons a as iha =>
      intro b hne
      cases b with
      | nil => exact Or.inr rfl
      | cons b bs =>
          by_cases h1 : a < b
          · exact Or.inl ((strLtGo_cons_iff _ _ _ _).2 (Or.inl h1))
          · by_cases h2 : b < a
            · exact Or.inr ((strLtGo_cons_iff _ _ _ _).2 (Or.inl h2))
            · have he : a = b := by omega
              have hne' : as ≠ bs := by
                intro h
                exact hne (by rw [h, he])
              rcases iha bs hne' with h | h
              · exact Or.inl ((strLtGo_cons_iff _ _ _ _).2 (Or.inr ⟨he, h⟩))
              · exact Or.inr ((strLtGo_cons_iff _ _ _ _).2 (Or.inr ⟨by omega, h⟩))

/-- The order is transitive. -/
theorem strLtGo_trans : ∀ (a b c : List Nat),
    strLtGo a b = true → strLtGo b c = true → strLtGo a c = true := by
  intro a b c hab hbc
  match a, b, c with
  | [], [], _ => simp [strLtGo] at hab
  | [], _ :: _, [] => simp [strLtGo] at hbc
  | [], _ :: _, _ :: _ => simp [strLtGo]
  | _ :: _, [], _ => simp [strLtGo] at hab
  | _ :: _, _ :: _, [] => simp [strLtGo] at hbc
  | _ :: as, _ :: bs, _ :: cs =>
      rw [strLtGo_cons_iff] at hab hbc ⊢
      rcases hab with hab | ⟨habe, hab⟩
      · rcases hbc with hbc | ⟨hbce, hbc⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
      · rcases hbc with hbc | ⟨hbce, hbc⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, strLtGo_trans as bs cs hab hbc⟩

/-- Code-point lexicographic "less than" on strings. -/
def StrLt (a b : JStr) : Prop := strLtGo a b = true

theorem strLtGo_self (a : JStr) : strLtGo a a = false := strLtGo_irrefl a

theorem StrLt.irrefl (a : JStr) : ¬ StrLt a a := by
  unfold StrLt
  rw [strLtGo_self]
  simp

theorem StrLt.trans {a b c : JStr} (h1 : StrLt a b) (h2 : StrLt b c) : StrLt a c :=
  strLtGo_trans a b c h1 h2

theorem StrLt.total {a b : JStr} (h : a ≠ b) : StrLt a b ∨ StrLt b a :=
  strLtGo_total a b h

/-- A list of strings whose elements are strictly increasing in code-point
order (in particular, no repetitions). -/
def SortedStrings : List JStr → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => StrLt a b ∧ SortedStrings (b :: rest)

/-- Every element after the head is greater than the head. -/
theorem StrLt.all_of_sorted : ∀ (a b : JStr) (l : List JStr),
    StrLt a b → SortedStrings (b :: l) → ∀ c ∈ (b :: l), StrLt a c := by
  intro a b l
  induction l generalizing b with
  | nil =>
      intro hab hs c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact hab
  | cons d ds ih =>
      intro hab hs c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hab
      · have h1 : StrLt b d := hs.1
        have h2 : SortedStrings (d :: ds) := hs.2
        exact ih d (StrLt.trans hab h1) h2 c hc

/-- A strictly increasing list has no repetitions: object keys are unique. -/
theorem SortedStrings.nodup : ∀ (l : List JStr), SortedStrings l → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
      cases t with
      | nil => intro _; simp
      | cons b u =>
          intro hs
          have h1 : StrLt a b := hs.1
          have h2 : SortedStrings (b :: u) := hs.2
          have hmem : a ∉ (b :: u) := by
            intro ha
            exact StrLt.irrefl a (StrLt.all_of_sorted a b u h1 h2 a ha)
          exact List.nodup_cons.2 ⟨hmem, ih h2⟩

/-- Decision procedure for `SortedStrings`. -/
def sortedStringsB : List JStr → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => strLtGo a b && sortedStringsB (b :: rest)

theorem sortedStringsB_iff : ∀ (ls : List JStr), sortedStringsB ls = true ↔ SortedStrings ls := by
  intro ls
  induction ls with
  | nil => simp [sortedStringsB, SortedStrings]
  | cons a t ih =>
      cases t with
      | nil => simp [sortedStringsB, SortedStrings]
      | cons b u =>
          simp only [sortedStringsB, SortedStrings, Bool.and_eq_true, ih]
          rfl

instance : DecidablePred SortedStrings := fun ls =>
  decidable_of_iff (sortedStringsB ls = true) (sortedStringsB_iff ls)

/-- Dropping the head of a strictly increasing list keeps it strictly increasing. -/
theorem SortedStrings.tail {a : JStr} {l : List JStr} (h : SortedStrings (a :: l)) :
    SortedStrings l := by
  cases l with
  | nil => exact trivial
  | cons b u => exact h.2

/-! ## JSON values -/

mutual
  /-- JSON abstract syntax.  Object members are stored in canonical
  (strictly increasing key) order; see `SortedKeys`. -/
  inductive Json where
    | null : Json
    | bool (b : Bool) : Json
    | num (n : Num) : Json
    | str (s : JStr) : Json
    | arr (xs : List Json) : Json
    | obj (kvs : List KV) : Json

  /-- An object member. -/
  inductive KV where
    | mk (key : JStr) (value : Json) : KV
end

namespace KV

def key : KV → JStr
  | .mk k _ => k

def value : KV → Json
  | .mk _ v => v

end KV

/-- The keys of a list of members, in order. -/
def memberKeys (kvs : List KV) : List JStr := kvs.map KV.key

/-- Object members are canonically ordered: their keys are strictly increasing
in code-point order.  This implies in particular that keys are unique. -/
def SortedKeys (kvs : List KV) : Prop := SortedStrings (memberKeys kvs)

/-- Decision procedure for `SortedKeys`. -/
def sortedKeysB (kvs : List KV) : Bool := sortedStringsB (memberKeys kvs)

theorem sortedKeysB_iff {kvs : List KV} : sortedKeysB kvs = true ↔ SortedKeys kvs :=
  sortedStringsB_iff _

instance : DecidablePred SortedKeys := fun kvs =>
  decidable_of_iff (sortedKeysB kvs = true) (sortedKeysB_iff)

theorem SortedKeys.tail {m : KV} {ms : List KV} (h : SortedKeys (m :: ms)) : SortedKeys ms :=
  SortedStrings.tail h

/-- Canonically ordered members have pairwise distinct keys. -/
theorem SortedKeys.nodup {kvs : List KV} (h : SortedKeys kvs) : (kvs.map KV.key).Nodup :=
  SortedStrings.nodup _ h

mutual
  /-- Computable well-formedness check. -/
  def wfB : Json → Bool
    | .null | .bool _ => true
    | .num n => n.wfB
    | .str s => JStr.wfB s
    | .arr xs => wfList xs
    | .obj kvs => sortedKeysB kvs && wfKVs kvs
  termination_by j => sizeOf j
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- `wfB` on every element of a list. -/
  def wfList : List Json → Bool
    | [] => true
    | x :: xs => wfB x && wfList xs
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- `wfB` on a single member (key and value). -/
  def wfKV : KV → Bool
    | .mk k v => JStr.wfB k && wfB v
  termination_by m => sizeOf m
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- `wfB` on the members of an object. -/
  def wfKVs : List KV → Bool
    | [] => true
    | m :: ms => wfKV m && wfKVs ms
  termination_by ms => sizeOf ms
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

/-- Well-formedness (canonical form): every number is a canonical number,
every string and key consists of valid code points, object keys are strictly
increasing at every level, and every member value is well formed. -/
def Json.WF : Json → Prop
  | .null => True
  | .bool _ => True
  | .num n => n.WF
  | .str s => JStr.WF s
  | .arr xs => ∀ x ∈ xs, Json.WF x
  | .obj kvs =>
      SortedKeys kvs ∧ (∀ m ∈ kvs, JStr.WF (KV.key m)) ∧
        (∀ m ∈ kvs, Json.WF (KV.value m))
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

/-- A JSON string value from a Lean `String` (no lone surrogates). -/
def Json.ofString (s : String) : Json := .str (JStr.ofString s)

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
