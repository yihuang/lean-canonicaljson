/-
  Number-scanner completeness for `Fast.scanFast` (the `.num` fragment).

  `scanFast_render` needs, among other fragments, that the raw scanner's number
  reader `num` accepts the byte rendering of every well-formed `Num` and gives
  back the same value.  This file proves exactly that fragment:

  * `num_render` — for every `n : Num` with `n.WF`,
      `num (renderBytes (.num n)) (scanFuel (renderBytes (.num n)).size) 0
         = some (n, (renderBytes (.num n)).size)`,
    i.e. `num` accepts the rendering with `scanFuel`-many steps and returns the
    original number together with the input length;
  * `num_render_go` — the same statement for an arbitrary byte prefix and
    arbitrary extra fuel, which is the reusable form used by the remaining
    fragments of `scanFast_render`.

  The machinery on the way is generic and proof-relevant only through the byte
  facts it consumes:

  * `IsDecDigits` and `decDigitsVal` describe a run of decimal digit characters
    and its value, and relate it to `Nat.ofDigitChars` / `Nat.toDigits`
    (`decDigitsVal_toDigits`, `decDigitsVal_take_eq_div`,
    `decDigitsVal_drop_eq_mod`);
  * `digitsGo_decDigits` / `digitsGo_at` show the scanner's digit loop
    reproduces that value and stops at the first non-digit;
  * `frac_dot` / `frac_dot_at` and `frac_end` describe the fraction reader,
    including the `ip * 10 ^ scale + fp` recomposition and the
    "no trailing zero" check;
  * `num_int_scan`-style lemmas (`num_uint_scan`, `num_signed_scan`,
    `num_zero_scan`, `num_dec_dot_scan`, `num_dec_zero_scan` and their
    primed/negated variants) discharge the four shapes of canonical number
    renderings.

  `scratch/` is outside the lake globs, so this file is not part of the library
  build; check it with `lake env lean scratch/FastNumberProof.lean`.
-/
import LeanJson.FastProofLemmas

namespace LeanJson.Fast

/-! ## Byte-level digit facts -/

/-- `isDigit` as a numeric predicate on the byte value. -/
theorem isDigit_iff_toNat (c : UInt8) : isDigit c = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  unfold isDigit
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le, h30, h39]

theorem isDigit_false_iff_toNat (c : UInt8) :
    isDigit c = false ↔ ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
  rw [← isDigit_iff_toNat]
  exact Bool.eq_false_iff

/-- The byte value of a decimal digit character. -/
theorem digitChar_byte_toNat {d : Nat} (hd : d < 10) :
    ((Nat.digitChar d).val.toUInt8).toNat = 48 + d := by
  have hsize : UInt8.size = 256 := rfl
  have h256 : (Nat.digitChar d).toNat < 256 := by
    rw [Nat.toNat_digitChar_of_lt_ten hd]; omega
  rw [char_val_toUInt8_eq_ofNat h256,
    UInt8.toNat_ofNat_of_lt' (by rw [hsize]; exact h256)]
  exact Nat.toNat_digitChar_of_lt_ten hd

/-- The UTF-8 size of a decimal digit character. -/
theorem digitChar_utf8Size_one {d : Nat} (hd : d < 10) :
    (Nat.digitChar d).utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff]
  change (Nat.digitChar d).val.toNat ≤ (127 : UInt32).toNat
  change (Nat.digitChar d).toNat ≤ 127
  rw [Nat.toNat_digitChar_of_lt_ten hd]
  omega

theorem isDigit_digitChar {d : Nat} (hd : d < 10) :
    isDigit ((Nat.digitChar d).val.toUInt8) = true := by
  rw [isDigit_iff_toNat, digitChar_byte_toNat hd]
  omega

theorem not_isDigit_dot : isDigit (0x2E : UInt8) = false := by decide

theorem not_isDigit_ff : isDigit (0xFF : UInt8) = false := by decide

theorem not_isDigit_dash : isDigit (0x2D : UInt8) = false := by decide

/-- The byte at the end of an array is the end marker, which is not a digit. -/
theorem isDigit_bt_size (b : ByteArray) : isDigit (bt b b.size) = false := by
  rw [bt_of_ge (by omega)]
  exact not_isDigit_ff

/-! ## Lists of decimal digit characters -/

/-- A list of characters that are all ASCII decimal digits. -/
def IsDecDigits (ds : List Char) : Prop := ∀ c ∈ ds, 48 ≤ c.toNat ∧ c.toNat ≤ 57

namespace IsDecDigits

protected theorem cons {c : Char} {cs : List Char} (hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57)
    (hcs : IsDecDigits cs) : IsDecDigits (c :: cs) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact hc
  · exact hcs d hd

theorem tail {c : Char} {cs : List Char} (h : IsDecDigits (c :: cs)) : IsDecDigits cs :=
  fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem utf8Size_one {ds : List Char} (h : IsDecDigits ds) {c : Char} (hc : c ∈ ds) :
    c.utf8Size = 1 := by
  have hc' := h c hc
  rw [Char.utf8Size_eq_one_iff]
  change c.val.toNat ≤ (127 : UInt32).toNat
  change c.toNat ≤ 127
  omega

theorem byte_toNat {ds : List Char} (h : IsDecDigits ds) {c : Char} (hc : c ∈ ds) :
    (c.val.toUInt8).toNat = c.toNat :=
  toUInt8_toNat_eq_of_utf8Size_one (utf8Size_one h hc)

theorem isDigit_byte {ds : List Char} (h : IsDecDigits ds) {c : Char} (hc : c ∈ ds) :
    isDigit (c.val.toUInt8) = true := by
  rw [isDigit_iff_toNat, byte_toNat h hc]
  exact h c hc

theorem size_utf8Encode {ds : List Char} (h : IsDecDigits ds) :
    ds.utf8Encode.size = ds.length := by
  rw [utf8Encode_ascii_list ds (fun c hc => utf8Size_one h hc),
    List.size_toByteArray, List.length_map]

theorem take {ds : List Char} (h : IsDecDigits ds) (n : Nat) : IsDecDigits (ds.take n) :=
  fun c hc => h c (List.mem_of_mem_take hc)

theorem drop {ds : List Char} (h : IsDecDigits ds) (n : Nat) : IsDecDigits (ds.drop n) :=
  fun c hc => h c (List.mem_of_mem_drop hc)

theorem append {ds es : List Char} (h : IsDecDigits ds) (h' : IsDecDigits es) :
    IsDecDigits (ds ++ es) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · exact h' c hc

theorem replicate_zero (n : Nat) : IsDecDigits (List.replicate n '0') := by
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  decide

theorem toDigits (n : Nat) : IsDecDigits (Nat.toDigits 10 n) := by
  intro c hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hc' := (Char.isDigit_iff_toNat).1 hd
  have h0 : ('0'.toNat) = 48 := by decide
  have h9 : ('9'.toNat) = 57 := by decide
  omega

end IsDecDigits

/-- Decimal value of a decimal digit character. -/
def decDigitVal (c : Char) : Nat := c.toNat - 48

/-- Decimal value of a list of digit characters (most significant first). -/
def decDigitsVal (ds : List Char) : Nat :=
  ds.foldl (fun acc c => acc * 10 + decDigitVal c) 0

theorem foldl_decDigitVal (ds : List Char) (init : Nat) :
    ds.foldl (fun acc c => acc * 10 + decDigitVal c) init =
      Nat.ofDigitChars 10 ds init := by
  induction ds generalizing init with
  | nil => rfl
  | cons c cs ih =>
      rw [List.foldl_cons, Nat.ofDigitChars_cons]
      have h0 : ('0'.toNat) = 48 := by decide
      have hc : init * 10 + decDigitVal c = 10 * init + (c.toNat - '0'.toNat) := by
        unfold decDigitVal
        rw [h0, Nat.mul_comm]
      rw [hc, ih]

/-- The scanner's digit fold agrees with `Nat.ofDigitChars`. -/
theorem decDigitsVal_eq (ds : List Char) :
    decDigitsVal ds = Nat.ofDigitChars 10 ds 0 := by
  unfold decDigitsVal
  rw [foldl_decDigitVal]

/-- The value of the decimal digits of a literal is the literal. -/
theorem decDigitsVal_toDigits (n : Nat) : decDigitsVal (Nat.toDigits 10 n) = n := by
  rw [decDigitsVal_eq, Nat.ofDigitChars_ten_toDigits]

theorem foldl_decDigitVal_eq (ds : List Char) (init : Nat) :
    ds.foldl (fun acc c => acc * 10 + decDigitVal c) init
      = init * 10 ^ ds.length + decDigitsVal ds := by
  rw [foldl_decDigitVal, Nat.ofDigitChars_eq_ofDigitChars_zero, decDigitsVal_eq,
    Nat.mul_comm]

theorem decDigitsVal_append (ds es : List Char) :
    decDigitsVal (ds ++ es) = decDigitsVal ds * 10 ^ es.length + decDigitsVal es := by
  show List.foldl (fun acc c => acc * 10 + decDigitVal c) 0 (ds ++ es) = _
  rw [List.foldl_append, foldl_decDigitVal_eq]
  rfl

theorem decDigitsVal_cons (c : Char) (cs : List Char) :
    decDigitsVal (c :: cs) = decDigitsVal [c] * 10 ^ cs.length + decDigitsVal cs := by
  have h := decDigitsVal_append [c] cs
  rw [List.singleton_append] at h
  exact h

theorem decDigitsVal_replicate_zero (n : Nat) : decDigitsVal (List.replicate n '0') = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, decDigitsVal_cons, ih]
      simp [decDigitsVal, decDigitVal]

theorem decDigitsVal_singleton_le_nine (c : Char) (h : 48 ≤ c.toNat ∧ c.toNat ≤ 57) :
    decDigitsVal [c] ≤ 9 := by
  simp only [decDigitsVal, List.foldl_cons, List.foldl_nil]
  unfold decDigitVal
  omega

/-- A digit run denotes a number smaller than `10 ^ length`. -/
theorem decDigitsVal_lt {ds : List Char} (h : IsDecDigits ds) :
    decDigitsVal ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [decDigitsVal]
  | cons c cs ih =>
      have hcs : IsDecDigits cs := h.tail
      have hlen := ih hcs
      have hc9 := decDigitsVal_singleton_le_nine c (h c (by simp))
      have hlen2 : (c :: cs).length = (cs.length).succ := rfl
      rw [decDigitsVal_cons, hlen2, Nat.pow_succ]
      calc decDigitsVal [c] * 10 ^ cs.length + decDigitsVal cs
          ≤ 9 * 10 ^ cs.length + decDigitsVal cs :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hc9) _
        _ < 9 * 10 ^ cs.length + 10 ^ cs.length := Nat.add_lt_add_left hlen _
        _ = 10 ^ cs.length * 10 := by
            rw [Nat.mul_comm 9 (10 ^ cs.length), ← Nat.mul_succ]

/-! ## Splitting a digit run at the decimal point -/

/-- `n` written as `A * 10 ^ k + B` with `B < 10 ^ k`: the division and modulus. -/
theorem div_eq_of_eq_mul_add {n A B c : Nat} (hB : B < c) (h : n = A * c + B) :
    n / c = A := by
  have hc : 0 < c := by omega
  rw [h, Nat.add_comm (A * c) B, Nat.add_mul_div_right B A hc, Nat.div_eq_of_lt hB,
    Nat.zero_add]

theorem mod_eq_of_eq_mul_add {n A B c : Nat} (hB : B < c) (h : n = A * c + B) :
    n % c = B := by
  rw [h, Nat.mul_comm A c, Nat.add_comm (c * A) B, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hB]

/-- The leading digits of a digit run denote the value divided by `10 ^ k`. -/
theorem decDigitsVal_take_eq_div (ds : List Char) (n k : Nat) (hds : decDigitsVal ds = n)
    (hdig : IsDecDigits ds) (hk : k ≤ ds.length) :
    decDigitsVal (ds.take (ds.length - k)) = n / 10 ^ k := by
  have hlen : (ds.drop (ds.length - k)).length = k := by
    rw [List.length_drop]
    omega
  have hlt : decDigitsVal (ds.drop (ds.length - k)) < 10 ^ k := by
    have h := decDigitsVal_lt (hdig.drop (ds.length - k))
    rwa [hlen] at h
  have hcomp : decDigitsVal ds =
      decDigitsVal (ds.take (ds.length - k)) * 10 ^ (ds.drop (ds.length - k)).length +
        decDigitsVal (ds.drop (ds.length - k)) := by
    rw [← decDigitsVal_append, List.take_append_drop]
  rw [hlen] at hcomp
  have hcomp' : n = decDigitsVal (ds.take (ds.length - k)) * 10 ^ k +
      decDigitsVal (ds.drop (ds.length - k)) := by
    rw [← hds]
    exact hcomp
  exact (div_eq_of_eq_mul_add (c := 10 ^ k) hlt hcomp').symm

/-- The trailing digits of a digit run denote the value modulo `10 ^ k`. -/
theorem decDigitsVal_drop_eq_mod (ds : List Char) (n k : Nat) (hds : decDigitsVal ds = n)
    (hdig : IsDecDigits ds) (hk : k ≤ ds.length) :
    decDigitsVal (ds.drop (ds.length - k)) = n % 10 ^ k := by
  have hlen : (ds.drop (ds.length - k)).length = k := by
    rw [List.length_drop]
    omega
  have hlt : decDigitsVal (ds.drop (ds.length - k)) < 10 ^ k := by
    have h := decDigitsVal_lt (hdig.drop (ds.length - k))
    rwa [hlen] at h
  have hcomp : decDigitsVal ds =
      decDigitsVal (ds.take (ds.length - k)) * 10 ^ (ds.drop (ds.length - k)).length +
        decDigitsVal (ds.drop (ds.length - k)) := by
    rw [← decDigitsVal_append, List.take_append_drop]
  rw [hlen] at hcomp
  have hcomp' : n = decDigitsVal (ds.take (ds.length - k)) * 10 ^ k +
      decDigitsVal (ds.drop (ds.length - k)) := by
    rw [← hds]
    exact hcomp
  exact (mod_eq_of_eq_mul_add (c := 10 ^ k) hlt hcomp').symm

/-- The leading digit of a positive natural's decimal expansion. -/
theorem toDigits_decomp (m : Nat) (hm : 0 < m) :
    ∃ (d : Nat) (rest : List Char), 1 ≤ d ∧ d ≤ 9 ∧ Nat.toDigits 10 m = Nat.digitChar d :: rest := by
  have hne : m ≠ 0 := by omega
  have hchars : (NatLit.ofNat m).chars = Nat.toDigits 10 m := NatLit.chars_ofNat m
  have hlit : NatLit.ofNat m ≠ .zero := NatLit.ofNat_ne_zero m hne
  cases hl : NatLit.ofNat m with
  | zero => exact absurd hl hlit
  | nonzero first rest =>
      refine ⟨first.val + 1, rest.map Digit.toChar, by omega, by omega, ?_⟩
      rw [← hchars, hl]
      show NatLit.chars (.nonzero first rest) =
        Nat.digitChar (first.val + 1) :: rest.map Digit.toChar
      rw [NatLit.chars, NatLit.digitChars, NatLit.firstChar_eq_digitChar]

/-! ## Reading a run of digits -/

theorem utf8Size_one_of_toNat_le {c : Char} (h : c.toNat ≤ 127) : c.utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff]
  change c.val.toNat ≤ (127 : UInt32).toNat
  change c.toNat ≤ 127
  exact h

/-- The byte of a digit character, minus `0x30`, is its decimal value. -/
theorem sub_0x30_toNat {c : Char} (hlo : 48 ≤ c.toNat) (hhi : c.toNat ≤ 57) :
    (c.val.toUInt8 - 0x30).toNat = decDigitVal c := by
  have hsize : c.utf8Size = 1 := utf8Size_one_of_toNat_le (by omega)
  have hbyte : (c.val.toUInt8).toNat = c.toNat := toUInt8_toNat_eq_of_utf8Size_one hsize
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have hle : (0x30 : UInt8) ≤ c.val.toUInt8 := by
    rw [UInt8.le_iff_toNat_le, hbyte, h30]
    exact hlo
  rw [UInt8.toNat_sub_of_le _ _ hle, hbyte, h30]
  rfl

theorem byte_head_utf8Encode (c : Char) (cs : List Char) (h : c.utf8Size = 1) :
    bt ((c :: cs).utf8Encode) 0 = c.val.toUInt8 := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton h]
  exact bt_singleton2 c.val.toUInt8 cs.utf8Encode

theorem utf8Encode_cons_eq (c : Char) (cs : List Char) (h : c.utf8Size = 1) :
    (c :: cs).utf8Encode = [c.val.toUInt8].toByteArray ++ cs.utf8Encode := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton h]

theorem byte_head_append (pre : ByteArray) (c : Char) (cs : List Char) (h : c.utf8Size = 1) :
    bt (pre ++ (c :: cs).utf8Encode) pre.size = c.val.toUInt8 := by
  rw [utf8Encode_cons_eq c cs h, bt_prefix]
  exact bt_singleton2 c.val.toUInt8 cs.utf8Encode

theorem byte_size_singleton (c : Char) : [c].utf8Encode.size = c.utf8Size := by
  rw [utf8Encode_cons_size, List.utf8Encode_nil]
  simp

theorem byte_size_append_singleton (pre : ByteArray) (c : Char) (h : c.utf8Size = 1) :
    (pre ++ [c].utf8Encode).size = pre.size + 1 := by
  rw [ByteArray.size_append, byte_size_singleton, h]

theorem byte_at_utf8Encode (pre : ByteArray) (ds : List Char)
    (hds : ∀ c ∈ ds, c.utf8Size = 1) (k : Nat) (hk : k < ds.length) :
    bt (pre ++ ds.utf8Encode) (pre.size + k) = ds[k].val.toUInt8 := by
  rw [utf8Encode_ascii_list ds hds]
  have hk' : k < (ds.map (fun c => c.val.toUInt8)).length := by simpa using hk
  have h := bt_list_at pre ByteArray.empty (ds.map (fun c => c.val.toUInt8)) k hk'
  simpa [List.getElem_map] using h

/-- Byte at `pre.size + k` inside a digit run, with an arbitrary tail. -/
theorem byte_at_utf8Encode_tail (pre : ByteArray) (ds : List Char) (tail : ByteArray)
    (hds : ∀ c ∈ ds, c.utf8Size = 1) (k : Nat) (hk : k < ds.length) :
    bt (pre ++ ds.utf8Encode ++ tail) (pre.size + k) = ds[k].val.toUInt8 := by
  rw [bt_append_left (a := pre ++ ds.utf8Encode) (b := tail) (k := pre.size + k) (by
    rw [ByteArray.size_append, ascii_list_utf8Encode_size ds hds]
    omega)]
  exact byte_at_utf8Encode pre ds hds k hk

/-- The digit loop of the scanner reproduces the decimal value of a digit run,
stopping after it (the following byte is not a digit).  The run is followed by
an arbitrary byte array, so the lemma applies inside a larger document. -/
theorem digitsGo_decDigits_tail (pre : ByteArray) (ds : List Char) (tail : ByteArray)
    (f acc : Nat) (hds : IsDecDigits ds)
    (hstop : isDigit (bt (pre ++ ds.utf8Encode ++ tail) (pre.size + ds.length)) = false) :
    digitsGo (pre ++ ds.utf8Encode ++ tail) (f + ds.length) pre.size acc =
      (ds.foldl (fun a c => a * 10 + decDigitVal c) acc, pre.size + ds.length) := by
  induction ds generalizing pre f acc tail with
  | nil =>
      rw [List.utf8Encode_nil, List.length_nil, Nat.add_zero] at hstop ⊢
      simp only [ByteArray.append_empty] at hstop ⊢
      cases f with
      | zero => rfl
      | succ f =>
          rw [digitsGo.eq_2]
          simp [hstop]
  | cons c cs ih =>
      have hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := hds c (by simp)
      have hcs : IsDecDigits cs := hds.tail
      have hsize : c.utf8Size = 1 := IsDecDigits.utf8Size_one hds (by simp)
      have hall : ∀ d ∈ c :: cs, d.utf8Size = 1 := fun d hd => IsDecDigits.utf8Size_one hds hd
      have hpre : (pre ++ [c].utf8Encode).size = pre.size + 1 :=
        byte_size_append_singleton pre c hsize
      have hbody : pre ++ (c :: cs).utf8Encode ++ tail =
          (pre ++ [c].utf8Encode) ++ cs.utf8Encode ++ tail := by
        rw [List.utf8Encode_cons]
        simp only [ByteArray.append_assoc]
      have hbt : bt (pre ++ (c :: cs).utf8Encode ++ tail) pre.size = c.val.toUInt8 := by
        have h := byte_at_utf8Encode_tail pre (c :: cs) tail hall 0 (by simp)
        simpa using h
      have hdig : isDigit (bt (pre ++ (c :: cs).utf8Encode ++ tail) pre.size) = true := by
        rw [hbt]
        exact IsDecDigits.isDigit_byte hds (by simp)
      have hstop' : isDigit (bt ((pre ++ [c].utf8Encode) ++ cs.utf8Encode ++ tail)
          ((pre ++ [c].utf8Encode).size + cs.length)) = false := by
        have hidx : (pre ++ [c].utf8Encode).size + cs.length =
            pre.size + (c :: cs).length := by
          rw [hpre, List.length_cons]
          omega
        rw [hidx, ← hbody]
        exact hstop
      have hfuel : f + (c :: cs).length = (f + cs.length) + 1 := by
        rw [List.length_cons]; omega
      rw [hfuel, digitsGo.eq_2, hdig, hbt, hbody, ← hpre]
      have hrec := ih (pre := pre ++ [c].utf8Encode) (f := f) (tail := tail)
        (acc := acc * 10 + (c.val.toUInt8 - 0x30).toNat) hcs hstop'
      rw [hrec]
      have hv : (c.val.toUInt8 - 0x30).toNat = decDigitVal c := sub_0x30_toNat hc.1 hc.2
      have hi : (pre ++ [c].utf8Encode).size + cs.length = pre.size + (c :: cs).length := by
        rw [hpre, List.length_cons]
        omega
      rw [hv, hi, List.foldl_cons]
      rfl

/-- `digitsGo` on a digit run with no trailing bytes. -/
theorem digitsGo_decDigits (pre : ByteArray) (ds : List Char) (f acc : Nat)
    (hds : IsDecDigits ds)
    (hstop : isDigit (bt (pre ++ ds.utf8Encode) (pre.size + ds.length)) = false) :
    digitsGo (pre ++ ds.utf8Encode) (f + ds.length) pre.size acc =
      (ds.foldl (fun a c => a * 10 + decDigitVal c) acc, pre.size + ds.length) := by
  have h := digitsGo_decDigits_tail pre ds ByteArray.empty f acc hds (by simpa using hstop)
  simpa using h

/-- `digitsGo` with any fuel large enough to cover the digit run, with a tail. -/
theorem digitsGo_decDigits_le_tail (pre : ByteArray) (ds : List Char) (tail : ByteArray)
    (F acc : Nat) (hds : IsDecDigits ds) (hle : ds.length ≤ F)
    (hstop : isDigit (bt (pre ++ ds.utf8Encode ++ tail) (pre.size + ds.length)) = false) :
    digitsGo (pre ++ ds.utf8Encode ++ tail) F pre.size acc =
      (ds.foldl (fun a c => a * 10 + decDigitVal c) acc, pre.size + ds.length) := by
  have hF : F = (F - ds.length) + ds.length := (Nat.sub_add_cancel hle).symm
  rw [hF]
  exact digitsGo_decDigits_tail pre ds tail (F - ds.length) acc hds hstop

/-- `digitsGo` with any fuel large enough to cover the digit run. -/
theorem digitsGo_decDigits_le (pre : ByteArray) (ds : List Char) (F acc : Nat)
    (hds : IsDecDigits ds) (hle : ds.length ≤ F)
    (hstop : isDigit (bt (pre ++ ds.utf8Encode) (pre.size + ds.length)) = false) :
    digitsGo (pre ++ ds.utf8Encode) F pre.size acc =
      (ds.foldl (fun a c => a * 10 + decDigitVal c) acc, pre.size + ds.length) := by
  have h := digitsGo_decDigits_le_tail pre ds ByteArray.empty F acc hds hle (by simpa using hstop)
  simpa using h

/-! ## The fraction reader -/

/-- `frac` on input without a decimal point returns the integer. -/
theorem frac_end (pre : ByteArray) (neg : Bool) (ip f : Nat)
    (hdot : bt pre pre.size ≠ 0x2E) :
    frac pre (f + 1) pre.size neg ip =
      if neg && ip == 0 then none
      else some (Num.int (if neg then -(Int.ofNat ip) else Int.ofNat ip), pre.size) := by
  rw [show f + 1 = Nat.succ f from rfl, frac.eq_2,
    if_neg (by intro h; exact hdot (beq_iff_eq.mp h))]

theorem bt_dot (pre : ByteArray) (rest : ByteArray) :
    bt (pre ++ [0x2E].toByteArray ++ rest) pre.size = 0x2E := by
  rw [ByteArray.append_assoc, bt_prefix]
  exact bt_singleton2 0x2E rest

theorem bt_dot_next (pre : ByteArray) (c : Char) (cs : List Char) (h : c.utf8Size = 1) :
    bt (pre ++ [0x2E].toByteArray ++ (c :: cs).utf8Encode) (pre.size + 1) = c.val.toUInt8 := by
  have hd : ([0x2E].toByteArray).size = 1 := by simp
  have hsz : (pre ++ [0x2E].toByteArray).size = pre.size + 1 := by
    rw [ByteArray.size_append, hd]
  rw [utf8Encode_cons_eq c cs h, ← hsz]
  show bt ((pre ++ [0x2E].toByteArray) ++
      ([c.val.toUInt8].toByteArray ++ cs.utf8Encode)) ((pre ++ [0x2E].toByteArray).size + 0)
    = c.val.toUInt8
  rw [bt_append_right]
  exact bt_singleton2 _ _

/-- `frac` on input with a decimal point followed by the digit run `fd`. -/
theorem frac_dot (pre : ByteArray) (fd : List Char) (neg : Bool) (ip F : Nat)
    (hne : fd ≠ [])
    (hds : IsDecDigits fd)
    (hle : fd.length ≤ F)
    (hstop : isDigit (bt (pre ++ [0x2E].toByteArray ++ fd.utf8Encode)
      (pre.size + 1 + fd.length)) = false) :
    frac (pre ++ [0x2E].toByteArray ++ fd.utf8Encode) (F + 1) pre.size neg ip =
      (if (ip * 10 ^ fd.length + decDigitsVal fd) % 10 == 0 then none
       else some (Num.dec (if neg then -(Int.ofNat (ip * 10 ^ fd.length + decDigitsVal fd))
            else Int.ofNat (ip * 10 ^ fd.length + decDigitsVal fd)) fd.length,
          pre.size + 1 + fd.length)) := by
  cases fd with
  | nil => exact absurd rfl hne
  | cons c cs =>
    have hc : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := hds c (by simp)
    have hsize : c.utf8Size = 1 := IsDecDigits.utf8Size_one hds (by simp)
    have hdot : bt (pre ++ [0x2E].toByteArray ++ (c :: cs).utf8Encode) pre.size = 0x2E :=
      bt_dot pre _
    have hnext : bt (pre ++ [0x2E].toByteArray ++ (c :: cs).utf8Encode) (pre.size + 1) =
        c.val.toUInt8 := bt_dot_next pre c cs hsize
    have hdig : isDigit (bt (pre ++ [0x2E].toByteArray ++ (c :: cs).utf8Encode)
        (pre.size + 1)) = true := by
      rw [hnext]
      exact IsDecDigits.isDigit_byte hds (by simp)
    have hidx : (pre ++ [0x2E].toByteArray).size + (c :: cs).length =
        pre.size + 1 + (c :: cs).length := by
      rw [ByteArray.size_append]
      simp
    have hstop' : isDigit (bt ((pre ++ [0x2E].toByteArray) ++ (c :: cs).utf8Encode)
        ((pre ++ [0x2E].toByteArray).size + (c :: cs).length)) = false := by
      rw [hidx]
      exact hstop
    rw [show F + 1 = Nat.succ F from rfl, frac.eq_2,
      if_pos (beq_iff_eq.mpr hdot), if_pos hdig]
    have hgo := digitsGo_decDigits_le (pre := pre ++ [0x2E].toByteArray) (ds := c :: cs)
      (F := F) (acc := 0) hds (by simpa using hle) hstop'
    have hsz : (pre ++ [0x2E].toByteArray).size = pre.size + 1 := by
      rw [ByteArray.size_append]
      simp
    rw [← hsz, hgo, hsz]
    dsimp only
    rw [show pre.size + 1 + (c :: cs).length - (pre.size + 1) = (c :: cs).length by omega]
    rfl


/-! ## Generic byte accessors -/

theorem bt_byte_head (pre : ByteArray) (p0 : UInt8) (rest : ByteArray) :
    bt (pre ++ [p0].toByteArray ++ rest) pre.size = p0 := by
  rw [ByteArray.append_assoc, bt_prefix]
  exact bt_singleton2 p0 rest

theorem bt_byte_next (pre : ByteArray) (p0 : UInt8) (c : Char) (cs : List Char)
    (h : c.utf8Size = 1) :
    bt (pre ++ [p0].toByteArray ++ (c :: cs).utf8Encode) (pre.size + 1) = c.val.toUInt8 := by
  have hd : ([p0].toByteArray).size = 1 := by simp
  have hsz : (pre ++ [p0].toByteArray).size = pre.size + 1 := by
    rw [ByteArray.size_append, hd]
  rw [utf8Encode_cons_eq c cs h, ← hsz]
  show bt ((pre ++ [p0].toByteArray) ++
      ([c.val.toUInt8].toByteArray ++ cs.utf8Encode)) ((pre ++ [p0].toByteArray).size + 0)
    = c.val.toUInt8
  rw [bt_append_right]
  exact bt_singleton2 _ _

theorem ut8_size_byte (b : UInt8) : ([b].toByteArray).size = 1 := by simp

theorem sing_dash_utf8 (ds : List Char) :
    (['-'] ++ ds).utf8Encode = [0x2D].toByteArray ++ ds.utf8Encode := by
  rw [List.singleton_append, utf8Encode_cons_eq '-' ds (by decide),
    show ('-').val.toUInt8 = 0x2D from by decide]

theorem sing_zero_utf8 (ds : List Char) :
    (['0'] ++ ds).utf8Encode = [0x30].toByteArray ++ ds.utf8Encode := by
  rw [List.singleton_append, utf8Encode_cons_eq '0' ds (by decide),
    show ('0').val.toUInt8 = 0x30 from by decide]

theorem dot_cons_utf8 (ds : List Char) :
    ('.' :: ds).utf8Encode = [0x2E].toByteArray ++ ds.utf8Encode := by
  rw [utf8Encode_cons_eq '.' ds (by decide),
    show ('.').val.toUInt8 = 0x2E from by decide]

theorem cons_dot_utf8 (ds : List Char) :
    (['.'] ++ ds).utf8Encode = [0x2E].toByteArray ++ ds.utf8Encode := by
  rw [List.singleton_append, utf8Encode_cons_eq '.' ds (by decide),
    show ('.').val.toUInt8 = 0x2E from by decide]

theorem ofNat_beq_false {m n : Nat} (hm : m < 256) (hn : n < 256) (h : m ≠ n) :
    (UInt8.ofNat m == UInt8.ofNat n) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have h2 : (UInt8.ofNat m).toNat = (UInt8.ofNat n).toNat :=
    (UInt8.toNat_inj).mpr (beq_iff_eq.mp he)
  rw [UInt8.toNat_ofNat_of_lt' hm, UInt8.toNat_ofNat_of_lt' hn] at h2
  exact h h2

theorem ofNat_le_ofNat {m n : Nat} (hm : m < 256) (hn : n < 256) (h : n ≤ m) :
    UInt8.ofNat n ≤ UInt8.ofNat m := by
  rw [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat_of_lt' hn, UInt8.toNat_ofNat_of_lt' hm]
  exact h

theorem ofNat_le_ofNat' {m n : Nat} (hm : m < 256) (hn : n < 256) (h : m ≤ n) :
    UInt8.ofNat m ≤ UInt8.ofNat n :=
  ofNat_le_ofNat hn hm h

/-- The byte of a nonzero decimal digit, against the scanner's branch tests. -/
theorem digit_byte_branch {d : Nat} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    ((UInt8.ofNat (48 + d) == 0x2D) = false) ∧
    ((UInt8.ofNat (48 + d) == 0x30) = false) ∧
      (((0x31 : UInt8) ≤ UInt8.ofNat (48 + d) &&
        UInt8.ofNat (48 + d) ≤ (0x39 : UInt8)) = true) := by
  have h256 : 48 + d < 256 := by omega
  have hne2D : (UInt8.ofNat (48 + d) == 0x2D) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have h2 : (UInt8.ofNat (48 + d)).toNat = (0x2D : UInt8).toNat :=
      (UInt8.toNat_inj).mpr (beq_iff_eq.mp he)
    rw [UInt8.toNat_ofNat_of_lt' h256] at h2
    have h4 : (0x2D : UInt8).toNat = 45 := by decide
    rw [h4] at h2
    omega
  refine ⟨hne2D, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro he
    have h2 : (UInt8.ofNat (48 + d)).toNat = (0x30 : UInt8).toNat :=
      (UInt8.toNat_inj).mpr (beq_iff_eq.mp he)
    rw [UInt8.toNat_ofNat_of_lt' h256] at h2
    have h30 : (0x30 : UInt8).toNat = 48 := by decide
    rw [h30] at h2
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    show UInt8.ofNat 49 ≤ UInt8.ofNat (48 + d) ∧ UInt8.ofNat (48 + d) ≤ UInt8.ofNat 57
    have h1 : (49 : Nat) ≤ 48 + d := by omega
    have h2 : (48 + d : Nat) ≤ 57 := by omega
    exact ⟨ofNat_le_ofNat' (m := 49) (n := 48 + d) (by decide) h256 h1,
      ofNat_le_ofNat (m := 57) (n := 48 + d) (by decide) h256 h2⟩

/-- `isDigit` false for a byte that is not a digit. -/
theorem not_digit_ofNat {m : Nat} (hm : m < 256) (h : ¬ (48 ≤ m ∧ m ≤ 57)) :
    isDigit (UInt8.ofNat m) = false := by
  rw [isDigit_false_iff_toNat, UInt8.toNat_ofNat_of_lt' hm]
  exact h

/-! ## The number reader on `.int` renderings -/

theorem bt_end_ne_dot (b : ByteArray) : bt b b.size ≠ 0x2E := by
  rw [bt_of_ge (by omega)]
  decide

theorem bt_end_isDigit_false (b : ByteArray) : isDigit (bt b b.size) = false := by
  rw [bt_of_ge (by omega)]
  exact not_isDigit_ff

/-- The scanner reads a rendered `0` back. -/
theorem num_zero_scan (pre : ByteArray) (f : Nat) :
    num (pre ++ [0x30].toByteArray) (f + 3) pre.size = some (Num.int 0, pre.size + 1) := by
  have h0 : bt (pre ++ [0x30].toByteArray) pre.size = 0x30 := by
    simpa using bt_byte_head pre 0x30 ByteArray.empty
  have hz : ((0x30 : UInt8) == 0x2D) = false := by decide
  have hz0 : ((0x30 : UInt8) == 0x30) = true := by decide
  have hsz : (pre ++ [0x30].toByteArray).size = pre.size + 1 := by
    rw [ByteArray.size_append]
    simp
  rw [show f + 3 = (f + 2) + 1 from rfl, num.eq_2]
  dsimp only
  simp only [h0, hz, hz0, Bool.false_eq_true, if_true, if_false]
  rw [← hsz, frac_end _ false 0 (f + 1) (bt_end_ne_dot _)]
  simp [hsz]


theorem utf8Encode_digit_cons (d : Nat) (rest : List Char) (hd : d < 10) :
    (Nat.digitChar d :: rest).utf8Encode =
      [UInt8.ofNat (48 + d)].toByteArray ++ rest.utf8Encode := by
  rw [utf8Encode_cons_eq _ _ (digitChar_utf8Size_one hd),
    show (Nat.digitChar d).val.toUInt8 = UInt8.ofNat (48 + d) from
      u8_ext_eq_ofNat (by omega) (digitChar_byte_toNat hd)]

theorem byte_head_of_digit (ds : List Char) (d : Nat) (rest : List Char)
    (hds : ds = Nat.digitChar d :: rest) (hd : d < 10) :
    bt ds.utf8Encode 0 = UInt8.ofNat (48 + d) := by
  rw [hds, utf8Encode_digit_cons d rest hd]
  exact bt_singleton2 _ _

/-- The scanner reads a non-empty decimal digit run back as a natural. -/
theorem num_uint_scan (pre : ByteArray) (ds : List Char) (d : Nat) (rest : List Char) (f : Nat)
    (hds : ds = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hdig : IsDecDigits ds) :
    num (pre ++ ds.utf8Encode) (f + ds.length + 2) pre.size
      = some (Num.int (Int.ofNat (decDigitsVal ds)), pre.size + ds.length) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  have hb0 : bt (pre ++ ds.utf8Encode) pre.size = UInt8.ofNat (48 + d) := by
    rw [bt_prefix]
    exact byte_head_of_digit ds d rest hds (by omega)
  have hbsz : (pre ++ ds.utf8Encode).size = pre.size + ds.length := by
    rw [ByteArray.size_append, IsDecDigits.size_utf8Encode hdig]
  have hstop : isDigit (bt (pre ++ ds.utf8Encode) (pre.size + ds.length)) = false := by
    rw [← hbsz]
    exact bt_end_isDigit_false _
  rw [show f + ds.length + 2 = (f + ds.length + 1) + 1 from rfl, num.eq_2]
  dsimp only
  simp only [hb0, hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_decDigits_le (pre := pre) (ds := ds) (F := f + ds.length + 1) (acc := 0)
    hdig (by omega) hstop
  rw [hgo]
  dsimp only
  rw [← hbsz, frac_end (pre ++ ds.utf8Encode) false _ (f + ds.length) (bt_end_ne_dot _)]
  simp [hbsz, decDigitsVal]


theorem decDigitsVal_cons_digitChar (d : Nat) (rest : List Char) (hd : d < 10) :
    decDigitsVal (Nat.digitChar d :: rest) =
      d * 10 ^ rest.length + decDigitsVal rest := by
  rw [decDigitsVal_cons]
  have h1 : decDigitsVal [Nat.digitChar d] = d := by
    simp only [decDigitsVal, List.foldl_cons, List.foldl_nil]
    unfold decDigitVal
    rw [Nat.toNat_digitChar_of_lt_ten hd]
    omega
  rw [h1]

theorem decDigitsVal_pos_of_head {ds : List Char} {d : Nat} {rest : List Char}
    (hds : ds = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd : d < 10) :
    0 < decDigitsVal ds := by
  rw [hds, decDigitsVal_cons_digitChar d rest hd]
  have hP : 0 < 10 ^ rest.length := Nat.pow_pos (by decide : 0 < 10)
  have hle : 10 ^ rest.length ≤ d * 10 ^ rest.length := by
    have := Nat.mul_le_mul_right (10 ^ rest.length) hd1
    simpa using this
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hP hle) (Nat.le_add_right _ _)

/-- The scanner reads a negated decimal digit run back. -/
theorem num_signed_scan (pre : ByteArray) (ds : List Char) (d : Nat) (rest : List Char) (f : Nat)
    (hds : ds = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hdig : IsDecDigits ds) :
    num (pre ++ [0x2D].toByteArray ++ ds.utf8Encode) (f + ds.length + 3) pre.size
      = some (Num.int (-(Int.ofNat (decDigitsVal ds))), pre.size + 1 + ds.length) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  have hdd : ((0x2D : UInt8) == 0x2D) = true := by decide
  have hszp : (pre ++ [0x2D].toByteArray).size = pre.size + 1 := by
    rw [ByteArray.size_append]
    simp
  have hb0 : bt (pre ++ [0x2D].toByteArray ++ ds.utf8Encode) pre.size = 0x2D :=
    bt_byte_head pre 0x2D ds.utf8Encode
  have hb1 : bt (pre ++ [0x2D].toByteArray ++ ds.utf8Encode) (pre.size + 1) =
      UInt8.ofNat (48 + d) := by
    rw [show pre.size + 1 = (pre ++ [0x2D].toByteArray).size from hszp.symm]
    show bt ((pre ++ [0x2D].toByteArray) ++ ds.utf8Encode)
      ((pre ++ [0x2D].toByteArray).size + 0) = UInt8.ofNat (48 + d)
    rw [bt_append_right]
    exact byte_head_of_digit ds d rest hds (by omega)
  have hbsz : (pre ++ [0x2D].toByteArray ++ ds.utf8Encode).size = pre.size + 1 + ds.length := by
    rw [ByteArray.size_append, ByteArray.size_append, IsDecDigits.size_utf8Encode hdig]
    simp
  have hstop : isDigit (bt (pre ++ [0x2D].toByteArray ++ ds.utf8Encode)
      (pre.size + 1 + ds.length)) = false := by
    rw [← hbsz]
    exact bt_end_isDigit_false _
  have hpos : (List.foldl (fun a c => a * 10 + decDigitVal c) 0 ds) ≠ 0 := by
    show decDigitsVal ds ≠ 0
    exact Nat.pos_iff_ne_zero.mp (decDigitsVal_pos_of_head hds hd1 (by omega))
  have hposb : ((List.foldl (fun a c => a * 10 + decDigitVal c) 0 ds == 0)) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun hh => hpos (beq_iff_eq.mp hh)
  rw [show f + ds.length + 3 = (f + ds.length + 2) + 1 from rfl, num.eq_2]
  dsimp only
  simp only [hdd, hb0, hb1, hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_decDigits_le (pre := pre ++ [0x2D].toByteArray) (ds := ds)
    (F := f + ds.length + 2) (acc := 0) hdig (by omega)
    (by rw [hszp]; exact hstop)
  rw [show pre.size + 1 = (pre ++ [0x2D].toByteArray).size from hszp.symm]
  rw [hgo]
  dsimp only
  rw [hszp, ← hbsz, frac_end (pre ++ [0x2D].toByteArray ++ ds.utf8Encode) true _
    (f + ds.length + 1) (bt_end_ne_dot _)]
  simp [hbsz, decDigitsVal, hposb]

/-! ## The number reader on `.dec` renderings -/

theorem decDigitChars_eq (l : NatLit) (k : Nat) :
    Num.decDigitChars l.digitList k =
      if k < l.chars.length then
        l.chars.take (l.chars.length - k) ++ '.' :: l.chars.drop (l.chars.length - k)
      else '0' :: '.' :: List.replicate (k - l.chars.length) '0' ++ l.chars := by
  unfold Num.decDigitChars
  have hlen : l.digitList.length = l.chars.length := by
    rw [← NatLit.digitList_chars, List.length_map]
  rw [hlen]
  split <;> simp only [List.map_take, List.map_drop, NatLit.digitList_chars]

/-- `decMagChars` in terms of the decimal digits of the magnitude. -/
theorem decMagChars_eq (m k : Nat) :
    Num.decMagChars m k =
      if k < (Nat.toDigits 10 m).length then
        (Nat.toDigits 10 m).take ((Nat.toDigits 10 m).length - k) ++
          '.' :: (Nat.toDigits 10 m).drop ((Nat.toDigits 10 m).length - k)
      else '0' :: '.' :: List.replicate (k - (Nat.toDigits 10 m).length) '0' ++
        Nat.toDigits 10 m := by
  unfold Num.decMagChars
  rw [decDigitChars_eq (NatLit.ofNat m) k, NatLit.chars_ofNat m]

theorem beq_nat_false_of_ne {n m : Nat} (h : n ≠ m) : ((n == m) : Bool) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  exact h (beq_iff_eq.mp hh)

/-- The scanner reads `int.digits '.' fd.digits` as the scaled decimal `n`. -/
theorem num_dec_dot_scan (pre : ByteArray) (n : Nat) (int fd : List Char) (d : Nat)
    (rest : List Char) (f : Nat)
    (hint_eq : int = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hint : IsDecDigits int) (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hip : decDigitsVal int = n / 10 ^ fd.length)
    (hfp : decDigitsVal fd = n % 10 ^ fd.length)
    (hmod : n % 10 ≠ 0) :
    num (pre ++ int.utf8Encode ++ [0x2E].toByteArray ++ fd.utf8Encode)
        (f + (int.length + fd.length + 1) + 2) pre.size
      = some (Num.dec (Int.ofNat n) fd.length,
          pre.size + (int.length + fd.length + 1)) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  have hall : ∀ c ∈ int, c.utf8Size = 1 := fun c hc => IsDecDigits.utf8Size_one hint hc
  have hszs : (pre ++ int.utf8Encode).size = pre.size + int.length := by
    rw [ByteArray.size_append, ascii_list_utf8Encode_size int hall]
  rw [ByteArray.append_assoc]
  have hb0 : bt ((pre ++ int.utf8Encode) ++ ([0x2E].toByteArray ++ fd.utf8Encode))
      pre.size = UInt8.ofNat (48 + d) := by
    have hb : bt ((pre ++ (Nat.digitChar d :: rest).utf8Encode) ++
        ([0x2E].toByteArray ++ fd.utf8Encode)) pre.size = UInt8.ofNat (48 + d) := by
      rw [utf8Encode_digit_cons d rest (by omega)]
      rw [bt_append_left
        (a := pre ++ ([UInt8.ofNat (48 + d)].toByteArray ++ rest.utf8Encode))
        (b := [0x2E].toByteArray ++ fd.utf8Encode) (k := pre.size) (by
          rw [ByteArray.size_append, ByteArray.size_append]
          simp
          omega)]
      rw [bt_prefix]
      exact bt_singleton2 _ _
    simpa only [← hint_eq] using hb
  have hstop : isDigit (bt ((pre ++ int.utf8Encode) ++
      ([0x2E].toByteArray ++ fd.utf8Encode)) (pre.size + int.length)) = false := by
    rw [← hszs]
    show isDigit (bt ((pre ++ int.utf8Encode) ++ ([0x2E].toByteArray ++ fd.utf8Encode))
      ((pre ++ int.utf8Encode).size + 0)) = false
    rw [bt_append_right, bt_singleton2]
    exact not_isDigit_dot
  rw [show f + (int.length + fd.length + 1) + 2 =
    (f + (int.length + fd.length + 1) + 1) + 1 from rfl, num.eq_2]
  dsimp only
  simp only [hb0, hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_decDigits_le_tail (pre := pre) (ds := int)
    (tail := [0x2E].toByteArray ++ fd.utf8Encode) (F := f + (int.length + fd.length + 1) + 1)
    (acc := 0) hint (by omega) hstop
  rw [hgo]
  dsimp only
  rw [← ByteArray.append_assoc, ← hszs]
  have hfracstop : isDigit (bt (pre ++ int.utf8Encode ++ [0x2E].toByteArray ++ fd.utf8Encode)
      ((pre ++ int.utf8Encode).size + 1 + fd.length)) = false := by
    have hsz : (pre ++ int.utf8Encode ++ [0x2E].toByteArray ++ fd.utf8Encode).size =
        (pre ++ int.utf8Encode).size + 1 + fd.length := by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        ascii_list_utf8Encode_size fd (fun c hc => IsDecDigits.utf8Size_one hfd hc)]
      simp
    rw [← hsz]
    exact bt_end_isDigit_false _
  rw [frac_dot (pre := pre ++ int.utf8Encode) (fd := fd) (neg := false) (ip := _)
    (F := f + (int.length + fd.length + 1)) hfdne hfd (by omega) hfracstop]
  have hmant : (List.foldl (fun a c => a * 10 + decDigitVal c) 0 int) * 10 ^ fd.length +
      decDigitsVal fd = n := by
    show decDigitsVal int * 10 ^ fd.length + decDigitsVal fd = n
    rw [hip, hfp]
    have h := Nat.div_add_mod n (10 ^ fd.length)
    rw [Nat.mul_comm] at h
    exact h
  have hmodb : ((n % 10 == 0) : Bool) = false := beq_nat_false_of_ne hmod
  simp only [hmant, hmodb, Bool.false_eq_true, if_true, if_false]
  simp only [Nat.add_assoc]
  congr 2
  omega

/-! ## Generic scanner steps, located by index

  These versions take the byte array and the relevant index directly, so the
  same lemmas serve for signed and unsigned renderings. -/

/-- The digit loop started at index `i0` over a digit run. -/
theorem digitsGo_at (b : ByteArray) (ds : List Char) (i0 F acc : Nat)
    (hds : IsDecDigits ds) (hle : ds.length ≤ F)
    (hbyte : ∀ (k : Nat) (hk : k < ds.length), bt b (i0 + k) = (ds[k]'hk).val.toUInt8)
    (hstop : isDigit (bt b (i0 + ds.length)) = false) :
    digitsGo b F i0 acc =
      (ds.foldl (fun a c => a * 10 + decDigitVal c) acc, i0 + ds.length) := by
  induction ds generalizing i0 F acc with
  | nil =>
      rw [List.length_nil, Nat.add_zero] at hstop ⊢
      cases F with
      | zero => rfl
      | succ F =>
          rw [digitsGo.eq_2]
          simp [hstop]
  | cons c cs ih =>
      have hc := hds c (by simp)
      have hcs := hds.tail
      obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := by
        have h : (c :: cs).length ≤ F := hle
        rw [List.length_cons] at h
        exact ⟨F - 1, by omega⟩
      have hF' : cs.length ≤ F' := by
        rw [List.length_cons] at hle
        omega
      have hb0 : bt b i0 = c.val.toUInt8 := by
        have h := hbyte 0 (by simp)
        simpa using h
      have hdig : isDigit (bt b i0) = true := by
        rw [hb0]
        exact IsDecDigits.isDigit_byte hds (by simp)
      have hbyte' : ∀ (k : Nat) (hk : k < cs.length), bt b (i0 + 1 + k) = (cs[k]'hk).val.toUInt8 := by
        intro k hk
        have hk1 : k + 1 < (c :: cs).length := by simp; omega
        have h := hbyte (k + 1) hk1
        rw [List.getElem_cons_succ] at h
        rw [show i0 + (k + 1) = i0 + 1 + k from by omega] at h
        exact h
      have hstop' : isDigit (bt b (i0 + 1 + cs.length)) = false := by
        have h : (c :: cs).length = cs.length + 1 := List.length_cons
        rw [h] at hstop
        rw [show i0 + (cs.length + 1) = i0 + 1 + cs.length from by omega] at hstop
        exact hstop
      rw [digitsGo.eq_2, hdig, hb0, if_pos rfl]
      have hrec := ih (i0 := i0 + 1) (F := F')
        (acc := acc * 10 + (c.val.toUInt8 - 0x30).toNat) hcs hF' hbyte' hstop'
      rw [hrec]
      have hv : (c.val.toUInt8 - 0x30).toNat = decDigitVal c := sub_0x30_toNat hc.1 hc.2
      have hi : i0 + 1 + cs.length = i0 + (c :: cs).length := by
        rw [List.length_cons]
        omega
      rw [hv, List.foldl_cons, hi]

/-- `frac` meeting a decimal point at index `i0`. -/
theorem frac_dot_at (b : ByteArray) (i0 : Nat) (neg : Bool) (ip F : Nat) (fd : List Char)
    (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hdot : bt b i0 = 0x2E)
    (hdig : isDigit (bt b (i0 + 1)) = true)
    (hbyte : ∀ (k : Nat) (hk : k < fd.length), bt b (i0 + 1 + k) = (fd[k]'hk).val.toUInt8)
    (hstop : isDigit (bt b (i0 + 1 + fd.length)) = false)
    (hle : fd.length ≤ F) :
    frac b (F + 1) i0 neg ip =
      (if (ip * 10 ^ fd.length + decDigitsVal fd) % 10 == 0 then none
       else some (Num.dec (if neg then -(Int.ofNat (ip * 10 ^ fd.length + decDigitsVal fd))
            else Int.ofNat (ip * 10 ^ fd.length + decDigitsVal fd)) fd.length,
          i0 + 1 + fd.length)) := by
  rw [show F + 1 = Nat.succ F from rfl, frac.eq_2,
    if_pos (beq_iff_eq.mpr hdot), if_pos hdig]
  have hgo := digitsGo_at b fd (i0 + 1) F 0 hfd hle hbyte hstop
  rw [hgo]
  dsimp only
  rw [show i0 + 1 + fd.length - (i0 + 1) = fd.length from by omega]
  simp only [decDigitsVal]
  rfl

/-- The number reader on a digit run followed by a decimal point (generic). -/
theorem num_digit_dot_at (b : ByteArray) (i i0 : Nat) (neg : Bool) (n : Nat)
    (int fd : List Char) (d : Nat) (rest : List Char) (f : Nat)
    (hint_eq : int = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hint : IsDecDigits int) (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hip : decDigitsVal int = n / 10 ^ fd.length)
    (hfp : decDigitsVal fd = n % 10 ^ fd.length)
    (hmod : n % 10 ≠ 0)
    (hstart : (if (bt b i == 0x2D) = true then i + 1 else i) = i0)
    (hneg : (bt b i == 0x2D) = neg)
    (hb0 : bt b i0 = UInt8.ofNat (48 + d))
    (hbyte : ∀ (k : Nat) (hk : k < int.length), bt b (i0 + k) = (int[k]'hk).val.toUInt8)
    (hdot : bt b (i0 + int.length) = 0x2E)
    (hdigfd : isDigit (bt b (i0 + int.length + 1)) = true)
    (hbytefd : ∀ (k : Nat) (hk : k < fd.length),
      bt b (i0 + int.length + 1 + k) = (fd[k]'hk).val.toUInt8)
    (hstopint : isDigit (bt b (i0 + int.length)) = false)
    (hstopfd : isDigit (bt b (i0 + int.length + 1 + fd.length)) = false) :
    num b (f + (int.length + fd.length + 1) + 2) i
      = some (Num.dec (if neg then -(Int.ofNat n) else Int.ofNat n) fd.length,
          i0 + int.length + 1 + fd.length) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  rw [show f + (int.length + fd.length + 1) + 2 =
    (f + (int.length + fd.length + 1) + 1) + 1 from rfl, num.eq_2]
  dsimp only
  rw [hstart, hneg, hb0]
  simp only [hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_at b int i0 (f + (int.length + fd.length + 1) + 1) 0
    hint (by omega) hbyte hstopint
  rw [hgo]
  dsimp only
  have hfrac := frac_dot_at b (i0 + int.length) neg
    (List.foldl (fun a c => a * 10 + decDigitVal c) 0 int)
    (f + (int.length + fd.length + 1)) fd hfd hfdne hdot hdigfd
    (by
      intro k hk
      have h := hbytefd k hk
      rwa [show i0 + int.length + 1 + k = (i0 + int.length) + 1 + k from by omega] at h)
    (by
      have h := hstopfd
      rwa [show i0 + int.length + 1 + fd.length = (i0 + int.length) + 1 + fd.length from by omega]
        at h)
    (by omega)
  rw [hfrac]
  have hmant : (List.foldl (fun a c => a * 10 + decDigitVal c) 0 int) * 10 ^ fd.length +
      decDigitsVal fd = n := by
    show decDigitsVal int * 10 ^ fd.length + decDigitsVal fd = n
    rw [hip, hfp]
    have h := Nat.div_add_mod n (10 ^ fd.length)
    rw [Nat.mul_comm] at h
    exact h
  have hmodb : ((n % 10 == 0) : Bool) = false := beq_nat_false_of_ne hmod
  rw [hmant, hmodb]
  simp only [Bool.false_eq_true, if_true, if_false]

/-- The number reader on `0.` followed by a digit run (generic). -/
theorem num_zero_dot_at (b : ByteArray) (i i0 : Nat) (neg : Bool) (n : Nat)
    (fd : List Char) (f : Nat)
    (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hval : decDigitsVal fd = n) (hmod : n % 10 ≠ 0)
    (hstart : (if (bt b i == 0x2D) = true then i + 1 else i) = i0)
    (hneg : (bt b i == 0x2D) = neg)
    (hb0 : bt b i0 = 0x30)
    (hdot : bt b (i0 + 1) = 0x2E)
    (hdig : isDigit (bt b (i0 + 1 + 1)) = true)
    (hbyte : ∀ (k : Nat) (hk : k < fd.length), bt b (i0 + 1 + 1 + k) = (fd[k]'hk).val.toUInt8)
    (hstop : isDigit (bt b (i0 + 1 + 1 + fd.length)) = false) :
    num b (f + (fd.length + 2) + 2) i
      = some (Num.dec (if neg then -(Int.ofNat n) else Int.ofNat n) fd.length,
          i0 + 1 + 1 + fd.length) := by
  have hz : ((0x30 : UInt8) == 0x2D) = false := by decide
  have hz0 : ((0x30 : UInt8) == 0x30) = true := by decide
  rw [show f + (fd.length + 2) + 2 = (f + (fd.length + 2) + 1) + 1 from rfl, num.eq_2]
  dsimp only
  rw [hstart, hneg, hb0]
  simp only [hz, hz0, Bool.false_eq_true, if_true, if_false]
  have hfrac := frac_dot_at b (i0 + 1) neg 0 (f + (fd.length + 2)) fd hfd hfdne hdot
    (by rwa [show i0 + 1 + 1 = (i0 + 1) + 1 from rfl] at hdig)
    (by
      intro k hk
      have h := hbyte k hk
      rwa [show i0 + 1 + 1 + k = (i0 + 1) + 1 + k from by omega] at h)
    (by
      have h := hstop
      rwa [show i0 + 1 + 1 + fd.length = (i0 + 1) + 1 + fd.length from by omega] at h)
    (by omega)
  rw [hfrac]
  have hmodb : ((n % 10 == 0) : Bool) = false := beq_nat_false_of_ne hmod
  simp only [Nat.zero_mul, Nat.zero_add, hval, hmodb, Bool.false_eq_true, if_true, if_false]

/-- `num_dec_dot_scan` with the body in right-nested form. -/
theorem num_dec_dot_scan' (pre : ByteArray) (n : Nat) (int fd : List Char) (d : Nat)
    (rest : List Char) (f : Nat)
    (hint_eq : int = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hint : IsDecDigits int) (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hip : decDigitsVal int = n / 10 ^ fd.length)
    (hfp : decDigitsVal fd = n % 10 ^ fd.length)
    (hmod : n % 10 ≠ 0) :
    num (pre ++ (int.utf8Encode ++ ([0x2E].toByteArray ++ fd.utf8Encode)))
        (f + (int.length + fd.length + 1) + 2) pre.size
      = some (Num.dec (Int.ofNat n) fd.length,
          pre.size + (int.length + fd.length + 1)) := by
  rw [show pre ++ (int.utf8Encode ++ ([0x2E].toByteArray ++ fd.utf8Encode)) =
    pre ++ int.utf8Encode ++ [0x2E].toByteArray ++ fd.utf8Encode from by
      simp only [ByteArray.append_assoc]]
  exact num_dec_dot_scan pre n int fd d rest f hint_eq hd1 hd9 hint hfd hfdne hip hfp hmod

/-! ## Number renderings -/

theorem renderBytes_num (n : Num) : renderBytes (.num n) = n.chars.utf8Encode := by
  rw [renderBytes, render_eq]
  show (String.ofList (Json.chars (.num n))).toUTF8 = n.chars.utf8Encode
  rw [Json.chars]
  exact String.toUTF8_ofList' n.chars

theorem intChars_eq (i : Int) :
    Num.intChars i = (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs := by
  unfold Num.intChars
  rw [NatLit.chars_ofNat]

theorem singleton_zero_utf8 : (['0'] : List Char).utf8Encode = [0x30].toByteArray := by
  have h := sing_zero_utf8 ([] : List Char)
  rw [List.append_nil, List.utf8Encode_nil, ByteArray.append_empty] at h
  exact h

theorem singleton_dash_utf8 : (['-'] : List Char).utf8Encode = [0x2D].toByteArray := by
  have h := sing_dash_utf8 ([] : List Char)
  rw [List.append_nil, List.utf8Encode_nil, ByteArray.append_empty] at h
  exact h

theorem neg_ofNat_natAbs {i : Int} (h : i < 0) : -(Int.ofNat i.natAbs) = i := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero h
  rw [Int.natAbs_negSucc, Int.negSucc_eq]
  congr 1

theorem ofNat_natAbs {i : Int} (h : 0 ≤ i) : Int.ofNat i.natAbs = i := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simp

theorem num_render_go_int (pre : ByteArray) (i : Int) (f : Nat) :
    num (pre ++ (Num.intChars i).utf8Encode) (f + (Num.intChars i).length + 2) pre.size
      = some (Num.int i, pre.size + (Num.intChars i).utf8Encode.size) := by
  rw [intChars_eq]
  by_cases hz : i.natAbs = 0
  · have hi : i = 0 := Int.natAbs_eq_zero.mp hz
    rw [hi]
    have hch : (if (0 : Int) < 0 then ['-'] else []) ++ Nat.toDigits 10 (0 : Int).natAbs =
        ['0'] := by
      simp [Int.natAbs_zero, Nat.toDigits_zero]
    rw [hch, singleton_zero_utf8]
    rw [show (['0'] : List Char).length = 1 from rfl]
    rw [show f + 1 + 2 = f + 3 from rfl]
    rw [num_zero_scan]
    simp
  · have hpos : 0 < i.natAbs := by omega
    obtain ⟨d, rest, hd1, hd9, hdst⟩ := toDigits_decomp i.natAbs hpos
    have hdig : IsDecDigits (Nat.toDigits 10 i.natAbs) := IsDecDigits.toDigits _
    have husz : ((Nat.toDigits 10 i.natAbs).utf8Encode).size = (Nat.toDigits 10 i.natAbs).length :=
      ascii_list_utf8Encode_size _ (fun c hc => IsDecDigits.utf8Size_one hdig hc)
    by_cases hneg : i < 0
    · have hch : (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs =
          ['-'] ++ Nat.toDigits 10 i.natAbs := by rw [if_pos hneg]
      rw [hch, sing_dash_utf8]
      rw [show (['-'] ++ Nat.toDigits 10 i.natAbs).length =
        (Nat.toDigits 10 i.natAbs).length + 1 from by
          rw [List.length_append, List.length_singleton]
          omega]
      rw [show f + ((Nat.toDigits 10 i.natAbs).length + 1) + 2 =
        f + (Nat.toDigits 10 i.natAbs).length + 3 from by omega]
      rw [← ByteArray.append_assoc]
      rw [num_signed_scan pre (Nat.toDigits 10 i.natAbs) d rest f hdst hd1 hd9 hdig]
      rw [decDigitsVal_toDigits, neg_ofNat_natAbs hneg]
      have hidx : pre.size + 1 + (Nat.toDigits 10 i.natAbs).length =
          pre.size + ([0x2D].toByteArray ++ (Nat.toDigits 10 i.natAbs).utf8Encode).size := by
        rw [ByteArray.size_append, husz]
        simp
        omega
      rw [hidx]
    · have hch : (if i < 0 then ['-'] else []) ++ Nat.toDigits 10 i.natAbs =
          Nat.toDigits 10 i.natAbs := by rw [if_neg hneg, List.nil_append]
      rw [hch]
      rw [num_uint_scan pre (Nat.toDigits 10 i.natAbs) d rest f hdst hd1 hd9 hdig]
      rw [decDigitsVal_toDigits, ofNat_natAbs (by omega)]
      have hidx : pre.size + (Nat.toDigits 10 i.natAbs).length =
          pre.size + ((Nat.toDigits 10 i.natAbs).utf8Encode).size := by
        rw [husz]
      rw [hidx]


theorem bt_ascii_zero (ds : List Char) (hds : ∀ c ∈ ds, c.utf8Size = 1) (hk : 0 < ds.length) :
    bt ds.utf8Encode 0 = (ds[0]'hk).val.toUInt8 := by
  have h := byte_at_utf8Encode ByteArray.empty ds hds 0 hk
  simpa using h

theorem bt_ascii_at (ds : List Char) (hds : ∀ c ∈ ds, c.utf8Size = 1) (k : Nat)
    (hk : k < ds.length) : bt ds.utf8Encode k = (ds[k]'hk).val.toUInt8 := by
  have h := byte_at_utf8Encode ByteArray.empty ds hds k hk
  simpa using h

theorem bt_ascii_at_tail (ds : List Char) (tail : ByteArray) (hds : ∀ c ∈ ds, c.utf8Size = 1)
    (k : Nat) (hk : k < ds.length) : bt (ds.utf8Encode ++ tail) k = (ds[k]'hk).val.toUInt8 := by
  rw [bt_append_left (a := ds.utf8Encode) (b := tail) (k := k)
    (by rw [ascii_list_utf8Encode_size ds hds]; omega)]
  exact bt_ascii_at ds hds k hk

theorem isDigit_ascii_zero {ds : List Char} (h : IsDecDigits ds) (hk : 0 < ds.length) :
    isDigit (bt ds.utf8Encode 0) = true := by
  rw [bt_ascii_zero ds (fun c hc => IsDecDigits.utf8Size_one h hc) hk]
  exact IsDecDigits.isDigit_byte h (List.getElem_mem hk)


theorem bt_after (A B : ByteArray) : bt (A ++ B) A.size = bt B 0 := bt_append_right A B 0

theorem bt_single_one (p0 : UInt8) (X : ByteArray) :
    bt ([p0].toByteArray ++ X) 1 = bt X 0 := by
  have h : ([p0].toByteArray).size = 1 := by simp
  rw [show (1 : Nat) = ([p0].toByteArray).size from h.symm]
  exact bt_append_right _ _ 0

theorem bt_single_add (p0 : UInt8) (X : ByteArray) (k : Nat) :
    bt ([p0].toByteArray ++ X) (1 + k) = bt X k := by
  have h : ([p0].toByteArray).size = 1 := by simp
  rw [show (1 : Nat) + k = ([p0].toByteArray).size + k from by rw [h]]
  exact bt_append_right _ _ k


/-- The scanner reads a negated `int.digits '.' fd.digits` as a negative decimal. -/
theorem num_dec_dot_scan_neg (pre : ByteArray) (n : Nat) (int fd : List Char) (d : Nat)
    (rest : List Char) (f : Nat)
    (hint_eq : int = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hint : IsDecDigits int) (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hip : decDigitsVal int = n / 10 ^ fd.length)
    (hfp : decDigitsVal fd = n % 10 ^ fd.length)
    (hmod : n % 10 ≠ 0) :
    num (pre ++ ([0x2D].toByteArray ++ (int.utf8Encode ++
        ([0x2E].toByteArray ++ fd.utf8Encode))))
        (f + (int.length + fd.length + 2) + 2) pre.size
      = some (Num.dec (-(Int.ofNat n)) fd.length,
          pre.size + (int.length + fd.length + 2)) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  have hdd : ((0x2D : UInt8) == 0x2D) = true := by decide
  have hall : ∀ c ∈ int, c.utf8Size = 1 := fun c hc => IsDecDigits.utf8Size_one hint hc
  have hallfd : ∀ c ∈ fd, c.utf8Size = 1 := fun c hc => IsDecDigits.utf8Size_one hfd hc
  have hintsz : int.utf8Encode.size = int.length := ascii_list_utf8Encode_size int hall
  have hfdsz : fd.utf8Encode.size = fd.length := ascii_list_utf8Encode_size fd hallfd
  have hfd0 : 0 < fd.length := List.length_pos_iff.mpr hfdne
  let BB : ByteArray := pre ++ ([0x2D].toByteArray ++ (int.utf8Encode ++
    ([0x2E].toByteArray ++ fd.utf8Encode)))
  let S : ByteArray := [0x2D].toByteArray ++ (int.utf8Encode ++
    ([0x2E].toByteArray ++ fd.utf8Encode))
  have hBB : BB = pre ++ S := rfl
  have hb0 : bt BB pre.size = 0x2D := by
    rw [hBB, bt_prefix]
    show bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) 0 = 0x2D
    exact bt_singleton2 _ _
  have hb1 : bt BB (pre.size + 1) = UInt8.ofNat (48 + d) := by
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) 1 = UInt8.ofNat (48 + d)
    rw [bt_single_one]
    rw [bt_ascii_at_tail int ([0x2E].toByteArray ++ fd.utf8Encode) hall 0
      (by rw [hint_eq]; simp)]
    simp only [hint_eq, List.getElem_cons_zero]
    exact u8_ext_eq_ofNat (by omega) (digitChar_byte_toNat (by omega))
  have hbyte : ∀ (k : Nat) (hk : k < int.length),
      bt BB (pre.size + 1 + k) = (int[k]'hk).val.toUInt8 := by
    intro k hk
    rw [show pre.size + 1 + k = pre.size + (1 + k) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + k) = (int[k]'hk).val.toUInt8
    rw [bt_single_add]
    exact bt_ascii_at_tail int ([0x2E].toByteArray ++ fd.utf8Encode) hall k hk
  have hstopint : isDigit (bt BB (pre.size + 1 + int.length)) = false := by
    rw [show pre.size + 1 + int.length = pre.size + (1 + int.length) from by omega]
    rw [hBB, bt_append_right]
    show isDigit (bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + int.length)) = false
    rw [bt_single_add]
    rw [show int.length = int.utf8Encode.size from hintsz.symm, bt_after, bt_singleton2]
    exact not_isDigit_dot
  have hdot : bt BB (pre.size + 1 + int.length) = 0x2E := by
    rw [show pre.size + 1 + int.length = pre.size + (1 + int.length) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + int.length) = 0x2E
    rw [bt_single_add]
    rw [show int.length = int.utf8Encode.size from hintsz.symm, bt_after, bt_singleton2]
  have hbytefd : ∀ (k : Nat) (hk : k < fd.length),
      bt BB (pre.size + 1 + int.length + 1 + k) = (fd[k]'hk).val.toUInt8 := by
    intro k hk
    rw [show pre.size + 1 + int.length + 1 + k =
      pre.size + (1 + (int.length + (1 + k))) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + (int.length + (1 + k))) =
      (fd[k]'hk).val.toUInt8
    rw [bt_single_add]
    rw [show int.length + (1 + k) = int.utf8Encode.size + (1 + k) from by rw [hintsz]]
    rw [bt_append_right, bt_single_add]
    rw [bt_ascii_at fd hallfd k hk]
  have hdigfd : isDigit (bt BB (pre.size + 1 + int.length + 1)) = true := by
    rw [show pre.size + 1 + int.length + 1 = pre.size + (1 + (int.length + (1 + 0)))
      from by omega]
    rw [hBB, bt_append_right]
    show isDigit (bt ([0x2D].toByteArray ++ (int.utf8Encode ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + (int.length + (1 + 0)))) = true
    rw [bt_single_add]
    rw [show int.length + (1 + 0) = int.utf8Encode.size + (1 + 0) from by rw [hintsz]]
    rw [bt_append_right, bt_single_add]
    rw [bt_ascii_zero fd hallfd hfd0]
    exact IsDecDigits.isDigit_byte hfd (List.getElem_mem hfd0)
  have hstopfd : isDigit (bt BB (pre.size + 1 + int.length + 1 + fd.length)) = false := by
    have hsub : (pre ++ S).size = pre.size + 1 + int.length + 1 + fd.length := by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, hintsz, hfdsz]
      simp
      omega
    rw [show pre.size + 1 + int.length + 1 + fd.length = (pre ++ S).size from hsub.symm]
    rw [← hBB]
    exact bt_end_isDigit_false _
  rw [show BB = pre ++ ([0x2D].toByteArray ++ (int.utf8Encode ++
    ([0x2E].toByteArray ++ fd.utf8Encode))) from rfl] at hb0 hb1 hbyte hstopint hdot hbytefd hdigfd hstopfd
  rw [show f + (int.length + fd.length + 2) + 2 =
    (f + (int.length + fd.length + 2) + 1) + 1 from rfl, num.eq_2]
  dsimp only
  simp only [hb0, hdd, hb1, hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_at (pre ++ ([0x2D].toByteArray ++ (int.utf8Encode ++
    ([0x2E].toByteArray ++ fd.utf8Encode)))) int (pre.size + 1)
    (f + (int.length + fd.length + 2) + 1) 0 hint (by omega) hbyte hstopint
  rw [hgo]
  dsimp only
  have hfrac := frac_dot_at (pre ++ ([0x2D].toByteArray ++ (int.utf8Encode ++
    ([0x2E].toByteArray ++ fd.utf8Encode)))) (pre.size + 1 + int.length) true
    (List.foldl (fun a c => a * 10 + decDigitVal c) 0 int)
    (f + (int.length + fd.length + 2)) fd hfd hfdne hdot hdigfd
    (by
      intro k hk
      have h := hbytefd k hk
      rwa [show pre.size + 1 + int.length + 1 + k = (pre.size + 1 + int.length) + 1 + k
        from by omega] at h)
    (by
      have h := hstopfd
      rwa [show pre.size + 1 + int.length + 1 + fd.length =
        (pre.size + 1 + int.length) + 1 + fd.length from by omega] at h)
    (by omega)
  rw [hfrac]
  have hmant : (List.foldl (fun a c => a * 10 + decDigitVal c) 0 int) * 10 ^ fd.length +
      decDigitsVal fd = n := by
    show decDigitsVal int * 10 ^ fd.length + decDigitsVal fd = n
    rw [hip, hfp]
    have h := Nat.div_add_mod n (10 ^ fd.length)
    rw [Nat.mul_comm] at h
    exact h
  have hmodb : ((n % 10 == 0) : Bool) = false := beq_nat_false_of_ne hmod
  rw [hmant, hmodb]
  simp only [Bool.false_eq_true, if_true, if_false]
  have hidx : pre.size + 1 + int.length + 1 + fd.length =
      pre.size + (int.length + fd.length + 2) := by omega
  rw [hidx]

/-- The scanner reads `0.digits` as a decimal. -/
theorem num_dec_zero_scan (pre : ByteArray) (n : Nat) (fd : List Char) (f : Nat)
    (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hval : decDigitsVal fd = n) (hmod : n % 10 ≠ 0) :
    num (pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)))
        (f + (fd.length + 2) + 2) pre.size
      = some (Num.dec (Int.ofNat n) fd.length, pre.size + (fd.length + 2)) := by
  have hallfd : ∀ c ∈ fd, c.utf8Size = 1 := fun c hc => IsDecDigits.utf8Size_one hfd hc
  have hfdsz : fd.utf8Encode.size = fd.length := ascii_list_utf8Encode_size fd hallfd
  have hfd0 : 0 < fd.length := List.length_pos_iff.mpr hfdne
  let BB : ByteArray := pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode))
  let S : ByteArray := [0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)
  have hBB : BB = pre ++ S := rfl
  have hz2D : ((0x30 : UInt8) == 0x2D) = false := by decide
  have hz30 : ((0x30 : UInt8) == 0x30) = true := by decide
  have hb0 : bt BB pre.size = 0x30 := by
    rw [hBB, bt_prefix]
    show bt ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) 0 = 0x30
    exact bt_singleton2 _ _
  have hb1 : bt BB (pre.size + 1) = 0x2E := by
    rw [hBB, bt_append_right]
    show bt ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) 1 = 0x2E
    rw [bt_single_one]
    exact bt_singleton2 _ _
  have hb2 : bt BB (pre.size + 1 + 1) = (fd[0]'hfd0).val.toUInt8 := by
    rw [show pre.size + 1 + 1 = pre.size + (1 + 1) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) (1 + 1) =
      (fd[0]'hfd0).val.toUInt8
    rw [bt_single_add, bt_single_one]
    exact bt_ascii_zero fd hallfd hfd0
  have hbyte : ∀ (k : Nat) (hk : k < fd.length),
      bt BB (pre.size + 1 + 1 + k) = (fd[k]'hk).val.toUInt8 := by
    intro k hk
    rw [show pre.size + 1 + 1 + k = pre.size + (1 + (1 + k)) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) (1 + (1 + k)) =
      (fd[k]'hk).val.toUInt8
    rw [bt_single_add, bt_single_add]
    exact bt_ascii_at fd hallfd k hk
  have hstop : isDigit (bt BB (pre.size + 1 + 1 + fd.length)) = false := by
    have hsub : (pre ++ S).size = pre.size + 1 + 1 + fd.length := by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, hfdsz]
      simp
      omega
    rw [show pre.size + 1 + 1 + fd.length = (pre ++ S).size from hsub.symm]
    rw [← hBB]
    exact bt_end_isDigit_false _
  rw [show BB = pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) from rfl]
    at hb0 hb1 hb2 hbyte hstop
  have hstart : (if (bt (pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)))
      pre.size == 0x2D) = true then pre.size + 1 else pre.size) = pre.size := by
    rw [hb0, hz2D]
    rfl
  have hneg : (bt (pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)))
      pre.size == 0x2D) = false := by
    rw [hb0, hz2D]
  rw [num_zero_dot_at (b := pre ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)))
    (i := pre.size) (i0 := pre.size) (neg := false) (n := n) (fd := fd) (f := f)
    hfd hfdne hval hmod hstart hneg hb0 hb1
    (by
      rw [hb2]
      exact IsDecDigits.isDigit_byte hfd (List.getElem_mem hfd0))
    (by
      intro k hk
      have h := hbyte k hk
      rwa [show pre.size + 1 + 1 + k = pre.size + 1 + 1 + k from rfl] at h)
    hstop]
  simp only [Bool.false_eq_true, if_false]
  have hidx : pre.size + 1 + 1 + fd.length = pre.size + (fd.length + 2) := by omega
  rw [hidx]

/-- The scanner reads `-0.digits` as a negative decimal. -/
theorem num_dec_zero_scan_neg (pre : ByteArray) (n : Nat) (fd : List Char) (f : Nat)
    (hfd : IsDecDigits fd) (hfdne : fd ≠ [])
    (hval : decDigitsVal fd = n) (hmod : n % 10 ≠ 0) :
    num (pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
        ([0x2E].toByteArray ++ fd.utf8Encode))))
        (f + (fd.length + 2) + 3) pre.size
      = some (Num.dec (-(Int.ofNat n)) fd.length, pre.size + 1 + (fd.length + 2)) := by
  have hallfd : ∀ c ∈ fd, c.utf8Size = 1 := fun c hc => IsDecDigits.utf8Size_one hfd hc
  have hfdsz : fd.utf8Encode.size = fd.length := ascii_list_utf8Encode_size fd hallfd
  have hfd0 : 0 < fd.length := List.length_pos_iff.mpr hfdne
  let BB : ByteArray := pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
    ([0x2E].toByteArray ++ fd.utf8Encode)))
  let S : ByteArray := [0x2D].toByteArray ++ ([0x30].toByteArray ++
    ([0x2E].toByteArray ++ fd.utf8Encode))
  have hBB : BB = pre ++ S := rfl
  have hd2D : ((0x2D : UInt8) == 0x2D) = true := by decide
  have hb0 : bt BB pre.size = 0x2D := by
    rw [hBB, bt_prefix]
    show bt ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) 0 = 0x2D
    exact bt_singleton2 _ _
  have hb1 : bt BB (pre.size + 1) = 0x30 := by
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) 1 = 0x30
    rw [bt_single_one]
    exact bt_singleton2 _ _
  have hb2 : bt BB (pre.size + 1 + 1) = 0x2E := by
    rw [show pre.size + 1 + 1 = pre.size + (1 + 1) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + 1) = 0x2E
    rw [bt_single_add, bt_single_one]
    exact bt_singleton2 _ _
  have hb3 : bt BB (pre.size + 1 + 1 + 1) = (fd[0]'hfd0).val.toUInt8 := by
    rw [show pre.size + 1 + 1 + 1 = pre.size + (1 + (1 + 1)) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + (1 + 1)) = (fd[0]'hfd0).val.toUInt8
    rw [bt_single_add, bt_single_add, bt_single_one]
    exact bt_ascii_zero fd hallfd hfd0
  have hbyte : ∀ (k : Nat) (hk : k < fd.length),
      bt BB (pre.size + 1 + 1 + 1 + k) = (fd[k]'hk).val.toUInt8 := by
    intro k hk
    rw [show pre.size + 1 + 1 + 1 + k = pre.size + (1 + (1 + (1 + k))) from by omega]
    rw [hBB, bt_append_right]
    show bt ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))) (1 + (1 + (1 + k))) = (fd[k]'hk).val.toUInt8
    rw [bt_single_add, bt_single_add, bt_single_add]
    exact bt_ascii_at fd hallfd k hk
  have hstop : isDigit (bt BB (pre.size + 1 + 1 + 1 + fd.length)) = false := by
    have hsub : (pre ++ S).size = pre.size + 1 + 1 + 1 + fd.length := by
      rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
        ByteArray.size_append, hfdsz]
      simp
      omega
    rw [show pre.size + 1 + 1 + 1 + fd.length = (pre ++ S).size from hsub.symm]
    rw [← hBB]
    exact bt_end_isDigit_false _
  rw [show BB = pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
    ([0x2E].toByteArray ++ fd.utf8Encode))) from rfl] at hb0 hb1 hb2 hb3 hbyte hstop
  have hstart : (if (bt (pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode)))) pre.size == 0x2D) = true then pre.size + 1
      else pre.size) = pre.size + 1 := by
    rw [hb0, hd2D]
    rfl
  have hneg : (bt (pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode)))) pre.size == 0x2D) = true := by
    rw [hb0, hd2D]
  rw [show f + (fd.length + 2) + 3 = f + 1 + (fd.length + 2) + 2 from by omega]
  rw [num_zero_dot_at (b := pre ++ ([0x2D].toByteArray ++ ([0x30].toByteArray ++
      ([0x2E].toByteArray ++ fd.utf8Encode))))
    (i := pre.size) (i0 := pre.size + 1) (neg := true) (n := n) (fd := fd) (f := f + 1)
    hfd hfdne hval hmod hstart hneg hb1 hb2
    (by
      rw [hb3]
      exact IsDecDigits.isDigit_byte hfd (List.getElem_mem hfd0))
    (by
      intro k hk
      have h := hbyte k hk
      rwa [show pre.size + 1 + 1 + 1 + k = (pre.size + 1) + 1 + 1 + k from by omega] at h)
    (by
      have h := hstop
      rwa [show pre.size + 1 + 1 + 1 + fd.length =
        (pre.size + 1) + 1 + 1 + fd.length from by omega] at h)]
  simp only [Bool.false_eq_true, if_false, if_true]
  have hidx : (pre.size + 1) + 1 + 1 + fd.length = pre.size + 1 + (fd.length + 2) := by omega
  rw [hidx]

theorem num_render_go_dec (pre : ByteArray) (m : Int) (k : Nat) (hk : k ≠ 0)
    (hm : m.natAbs % 10 ≠ 0) (f : Nat) :
    num (pre ++ (Num.chars (.dec m k)).utf8Encode)
        (f + (Num.chars (.dec m k)).length + 2) pre.size
      = some (Num.dec m k, pre.size + (Num.chars (.dec m k)).utf8Encode.size) := by
  have hn0 : 0 < m.natAbs := by
    rcases Nat.eq_zero_or_pos m.natAbs with h | h
    · exact absurd (by rw [h]) hm
    · exact h
  have hdig : IsDecDigits (Nat.toDigits 10 m.natAbs) := IsDecDigits.toDigits _
  have hval : decDigitsVal (Nat.toDigits 10 m.natAbs) = m.natAbs := decDigitsVal_toDigits _
  have hdssz : ((Nat.toDigits 10 m.natAbs).utf8Encode).size =
      (Nat.toDigits 10 m.natAbs).length :=
    ascii_list_utf8Encode_size _ (fun c hc => IsDecDigits.utf8Size_one hdig hc)
  rw [show Num.chars (.dec m k) = Num.signChars (m < 0) ++ Num.decMagChars m.natAbs k from rfl,
    decMagChars_eq]
  by_cases hlt : k < (Nat.toDigits 10 m.natAbs).length
  · let int : List Char := (Nat.toDigits 10 m.natAbs).take ((Nat.toDigits 10 m.natAbs).length - k)
    let fd : List Char := (Nat.toDigits 10 m.natAbs).drop ((Nat.toDigits 10 m.natAbs).length - k)
    rw [if_pos hlt]
    show num (pre ++ (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).utf8Encode)
        (f + (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).length + 2) pre.size
      = some (Num.dec m k, pre.size + (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).utf8Encode.size)
    have hint : IsDecDigits int := hdig.take _
    have hfd : IsDecDigits fd := hdig.drop _
    have hintlen : int.length = (Nat.toDigits 10 m.natAbs).length - k := by
      simp only [int, List.length_take]
      rw [Nat.min_eq_left (by omega)]
    have hfdlen : fd.length = k := by
      simp only [fd, List.length_drop]
      omega
    have hintne : int ≠ [] := by
      intro h
      have h0 : int.length = 0 := by rw [h]; rfl
      rw [hintlen] at h0
      omega
    have hfdne : fd ≠ [] := by
      intro h
      have h0 : fd.length = 0 := by rw [h]; rfl
      rw [hfdlen] at h0
      omega
    obtain ⟨d, rest, hd1, hd9, hdst⟩ := toDigits_decomp m.natAbs hn0
    have hkrest : k < rest.length + 1 := by
      have h := hlt
      rw [hdst, List.length_cons] at h
      exact h
    have hint_eq : int = Nat.digitChar d ::
        rest.take ((Nat.toDigits 10 m.natAbs).length - k - 1) := by
      have h1 : int = (Nat.digitChar d :: rest).take (rest.length + 1 - k) := by
        simp only [int]
        rw [hdst, List.length_cons]
      rw [h1, show rest.length + 1 - k = (rest.length + 1 - k - 1) + 1 from by omega,
        List.take_succ_cons]
      congr 1
      rw [hdst, List.length_cons]
    have hip : decDigitsVal int = m.natAbs / 10 ^ fd.length := by
      simp only [int]
      rw [hfdlen]
      exact decDigitsVal_take_eq_div _ _ _ hval hdig (by omega)
    have hfp : decDigitsVal fd = m.natAbs % 10 ^ fd.length := by
      simp only [fd]
      rw [hfdlen]
      exact decDigitsVal_drop_eq_mod _ _ _ hval hdig (by omega)
    have hintsz : int.utf8Encode.size = int.length :=
      ascii_list_utf8Encode_size int (fun c hc => IsDecDigits.utf8Size_one hint hc)
    have hfdsz : fd.utf8Encode.size = fd.length :=
      ascii_list_utf8Encode_size fd (fun c hc => IsDecDigits.utf8Size_one hfd hc)
    by_cases hm0 : m < 0
    · have hsign : Num.signChars (m < 0) = ['-'] := by
        simp [Num.signChars, hm0]
      have hbody : (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).utf8Encode =
          [0x2D].toByteArray ++ (int.utf8Encode ++ ([0x2E].toByteArray ++ fd.utf8Encode)) := by
        rw [hsign, sing_dash_utf8, List.utf8Encode_append, dot_cons_utf8]
      have hlen : (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).length =
          int.length + fd.length + 2 := by
        rw [hsign, List.length_append, List.length_singleton, List.length_append,
          List.length_cons]
        omega
      have hsz : ([0x2D].toByteArray ++ (int.utf8Encode ++
          ([0x2E].toByteArray ++ fd.utf8Encode))).size = int.length + fd.length + 2 := by
        simp only [ByteArray.size_append, hintsz, hfdsz, List.size_toByteArray,
          List.length_singleton]
        omega
      rw [hbody, hlen]
      rw [show f + (int.length + fd.length + 2) + 2 =
        f + (int.length + fd.length + 2) + 2 from rfl]
      rw [num_dec_dot_scan_neg pre m.natAbs int fd d
        (rest.take ((Nat.toDigits 10 m.natAbs).length - k - 1)) f hint_eq hd1 hd9 hint hfd
        hfdne hip hfp hm]
      rw [neg_ofNat_natAbs hm0, ← hfdlen, hsz]
    · have hsign : Num.signChars (m < 0) = [] := by
        simp [Num.signChars, hm0]
      have hbody : (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).utf8Encode =
          int.utf8Encode ++ ([0x2E].toByteArray ++ fd.utf8Encode) := by
        rw [hsign, List.nil_append, List.utf8Encode_append, dot_cons_utf8]
      have hlen : (Num.signChars (m < 0) ++ (int ++ '.' :: fd)).length =
          int.length + fd.length + 1 := by
        rw [hsign, List.nil_append, List.length_append, List.length_cons]
        omega
      have hsz : (int.utf8Encode ++ ([0x2E].toByteArray ++ fd.utf8Encode)).size =
          int.length + fd.length + 1 := by
        simp only [ByteArray.size_append, hintsz, hfdsz, List.size_toByteArray,
          List.length_singleton]
        omega
      rw [hbody, hlen]
      rw [num_dec_dot_scan' pre m.natAbs int fd d
        (rest.take ((Nat.toDigits 10 m.natAbs).length - k - 1)) f hint_eq hd1 hd9 hint hfd
        hfdne hip hfp hm]
      rw [ofNat_natAbs (by omega), ← hfdlen, hsz]
  · let fd : List Char := List.replicate (k - (Nat.toDigits 10 m.natAbs).length) '0' ++
      Nat.toDigits 10 m.natAbs
    rw [if_neg hlt]
    show num (pre ++ (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).utf8Encode)
        (f + (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).length + 2) pre.size
      = some (Num.dec m k, pre.size + (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).utf8Encode.size)
    have hfd : IsDecDigits fd :=
      IsDecDigits.append (IsDecDigits.replicate_zero _) hdig
    have hfdlen : fd.length = k := by
      simp only [fd, List.length_append, List.length_replicate]
      omega
    have hfdne : fd ≠ [] := by
      intro h
      have h0 : fd.length = 0 := by rw [h]; rfl
      rw [hfdlen] at h0
      exact hk h0
    have hvalB : decDigitsVal fd = m.natAbs := by
      simp only [fd]
      rw [decDigitsVal_append, decDigitsVal_replicate_zero, Nat.zero_mul, Nat.zero_add, hval]
    have hfdsz : fd.utf8Encode.size = fd.length :=
      ascii_list_utf8Encode_size fd (fun c hc => IsDecDigits.utf8Size_one hfd hc)
    by_cases hm0 : m < 0
    · have hsign : Num.signChars (m < 0) = ['-'] := by
        simp [Num.signChars, hm0]
      have hbody : (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).utf8Encode =
          [0x2D].toByteArray ++ ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)) := by
        rw [hsign, List.singleton_append, utf8Encode_cons_eq '-' _ (by decide),
          show ('-').val.toUInt8 = 0x2D from by decide, utf8Encode_cons_eq '0' _ (by decide),
          show ('0').val.toUInt8 = 0x30 from by decide, dot_cons_utf8]
      have hlen : (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).length = fd.length + 3 := by
        rw [hsign, List.length_append, List.length_singleton, List.length_cons,
          List.length_cons]
        omega
      have hsz : ([0x2D].toByteArray ++ ([0x30].toByteArray ++
          ([0x2E].toByteArray ++ fd.utf8Encode))).size = fd.length + 3 := by
        simp only [ByteArray.size_append, hfdsz, List.size_toByteArray, List.length_singleton]
        omega
      rw [hbody, hlen]
      rw [show f + (fd.length + 3) + 2 = f + (fd.length + 2) + 3 from by omega]
      rw [num_dec_zero_scan_neg pre m.natAbs fd f hfd hfdne hvalB hm]
      rw [neg_ofNat_natAbs hm0, ← hfdlen, hsz]
      have hidx2 : pre.size + 1 + (fd.length + 2) = pre.size + (fd.length + 3) := by omega
      rw [hidx2]
    · have hsign : Num.signChars (m < 0) = [] := by
        simp [Num.signChars, hm0]
      have hbody : (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).utf8Encode =
          [0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode) := by
        rw [hsign, List.nil_append, utf8Encode_cons_eq '0' _ (by decide),
          show ('0').val.toUInt8 = 0x30 from by decide, dot_cons_utf8]
      have hlen : (Num.signChars (m < 0) ++ ('0' :: '.' :: fd)).length = fd.length + 2 := by
        rw [hsign, List.nil_append, List.length_cons, List.length_cons]
      have hsz : ([0x30].toByteArray ++ ([0x2E].toByteArray ++ fd.utf8Encode)).size =
          fd.length + 2 := by
        simp only [ByteArray.size_append, hfdsz, List.size_toByteArray, List.length_singleton]
        omega
      rw [hbody, hlen]
      rw [num_dec_zero_scan pre m.natAbs fd f hfd hfdne hvalB hm]
      rw [ofNat_natAbs (by omega), ← hfdlen, hsz]

/-! ## The number fragment of scanner completeness -/

theorem digit_toChar_toNat_lt (d : Digit) : d.toChar.toNat < 128 := by
  have h := d.val.isLt
  rw [Digit.toChar_toNat]
  omega

theorem digits_map_toNat_lt {ds : List Digit} {c : Char} (hc : c ∈ ds.map Digit.toChar) :
    c.toNat < 128 := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hc
  exact digit_toChar_toNat_lt d

theorem decDigitChars_toNat_lt {ds : List Digit} {k : Nat} {c : Char}
    (hc : c ∈ Num.decDigitChars ds k) : c.toNat < 128 := by
  unfold Num.decDigitChars at hc
  split at hc
  · rcases List.mem_append.1 hc with hc | hc
    · exact digits_map_toNat_lt hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · exact digits_map_toNat_lt hc
  · rcases List.mem_cons.1 hc with rfl | hc
    · decide
    · rcases List.mem_cons.1 hc with rfl | hc
      · decide
      · rcases List.mem_append.1 hc with hc | hc
        · rw [List.eq_of_mem_replicate hc]
          decide
        · exact digits_map_toNat_lt hc

theorem signChars_toNat_lt {b : Bool} {c : Char} (hc : c ∈ Num.signChars b) :
    c.toNat < 128 := by
  unfold Num.signChars at hc
  split at hc
  · rw [List.mem_singleton.1 hc]
    decide
  · exact absurd hc (by simp)

theorem Num.chars_toNat_lt {n : Num} {c : Char} (hc : c ∈ n.chars) : c.toNat < 128 := by
  cases n with
  | int i =>
      simp only [Num.chars, Num.intChars] at hc
      rcases List.mem_append.1 hc with hc | hc
      · split at hc
        · rw [List.mem_singleton.1 hc]
          decide
        · exact absurd hc (by simp)
      · rw [NatLit.chars_ofNat] at hc
        have hd := Nat.isDigit_of_mem_toDigits (b := 10) (n := i.natAbs) (by decide) (by decide) hc
        have hc' := (Char.isDigit_iff_toNat).1 hd
        have h0 : ('0'.toNat) = 48 := by decide
        have h9 : ('9'.toNat) = 57 := by decide
        omega
  | dec m k =>
      simp only [Num.chars] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact signChars_toNat_lt hc
      · unfold Num.decMagChars at hc
        exact decDigitChars_toNat_lt hc

theorem utf8Encode_size_of_toNat_lt (ds : List Char) (h : ∀ c ∈ ds, c.toNat < 128) :
    ds.utf8Encode.size = ds.length :=
  ascii_list_utf8Encode_size ds (fun c hc => utf8Size_one_of_toNat_le (by have := h c hc; omega))

theorem Num.chars_utf8Encode_size (n : Num) :
    n.chars.utf8Encode.size = n.chars.length :=
  utf8Encode_size_of_toNat_lt n.chars (fun c hc => Num.chars_toNat_lt hc)

theorem num_render_go (pre : ByteArray) (n : Num) (hn : n.WF) (f : Nat) :
    num (pre ++ n.chars.utf8Encode) (f + n.chars.length + 2) pre.size
      = some (n, pre.size + n.chars.utf8Encode.size) := by
  cases n with
  | int i => exact num_render_go_int pre i f
  | dec m k =>
      obtain ⟨hk, hm⟩ := hn
      exact num_render_go_dec pre m k hk hm f

/-- The raw scanner reads the rendering of every well-formed number back. -/
theorem num_render (n : Num) (hn : n.WF) :
    num (renderBytes (.num n)) (scanFuel (renderBytes (.num n)).size) 0
      = some (n, (renderBytes (.num n)).size) := by
  rw [renderBytes_num]
  have hsz : n.chars.utf8Encode.size = n.chars.length := Num.chars_utf8Encode_size n
  have hgo := num_render_go ByteArray.empty n hn (n.chars.utf8Encode.size + 14)
  rw [ByteArray.empty_append] at hgo
  rw [← hsz] at hgo
  have hfuel : n.chars.utf8Encode.size + 14 + n.chars.utf8Encode.size + 2 =
      scanFuel n.chars.utf8Encode.size := by
    unfold scanFuel
    omega
  rw [hfuel] at hgo
  simp only [ByteArray.size_empty, Nat.zero_add] at hgo
  exact hgo
