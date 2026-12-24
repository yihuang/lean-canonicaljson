import LeanJson.FastCore
open LeanJson
namespace LeanJson.Fast



-- paste utf8 lemmas from /tmp/Utf8Lemmas without namespace wrappers
private theorem index_zero_of_lt128_size2 {c : Char} (h : c.utf8Size = 2)
    {i : Nat} (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) : i = 0 := by
  simp only [String.utf8EncodeChar_eq_cons_cons h] at hi hlt
  simp at hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      simp at hlt
      have := Nat.right_le_or (n := c.toUInt8.toNat &&& 63) (m := 128)
      omega
    | succ i => omega

private theorem index_zero_of_lt128_size3 {c : Char} (h : c.utf8Size = 3)
    {i : Nat} (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) : i = 0 := by
  simp only [String.utf8EncodeChar_eq_cons_cons_cons h] at hi hlt
  simp at hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      simp at hlt
      have := Nat.right_le_or (n := c.toNat >>> 6 % 256 &&& 63) (m := 128)
      omega
    | succ i =>
      cases i with
      | zero =>
        simp at hlt
        have := Nat.right_le_or (n := c.toUInt8.toNat &&& 63) (m := 128)
        omega
      | succ i => omega

private theorem index_zero_of_lt128_size4 {c : Char} (h : c.utf8Size = 4)
    {i : Nat} (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) : i = 0 := by
  simp only [String.utf8EncodeChar_eq_cons_cons_cons_cons h] at hi hlt
  simp at hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      simp at hlt
      have := Nat.right_le_or (n := c.toNat >>> 12 % 256 &&& 63) (m := 128)
      omega
    | succ i =>
      cases i with
      | zero =>
        simp at hlt
        have := Nat.right_le_or (n := c.toNat >>> 6 % 256 &&& 63) (m := 128)
        omega
      | succ i =>
        cases i with
        | zero =>
          simp at hlt
          have := Nat.right_le_or (n := c.toUInt8.toNat &&& 63) (m := 128)
          omega
        | succ i => omega

theorem index_zero_of_toNat_lt128 {c : Char} {i : Nat}
    (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) : i = 0 := by
  obtain h|h|h|h := Char.utf8Size_eq c
  · have : (String.utf8EncodeChar c).length = 1 := by simpa using h
    omega
  · exact index_zero_of_lt128_size2 h hi hlt
  · exact index_zero_of_lt128_size3 h hi hlt
  · exact index_zero_of_lt128_size4 h hi hlt

private theorem size_one_of_size_ne_one_and_lt128 {c : Char}
    {i : Nat} (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) (hs : c.utf8Size ≠ 1) :
    False := by
  have hi0 := index_zero_of_toNat_lt128 hi hlt
  subst hi0
  obtain h|h|h|h := Char.utf8Size_eq c
  · contradiction
  · simp only [String.utf8EncodeChar_eq_cons_cons h] at hlt
    simp at hlt
    have := Nat.right_le_or (n := c.toNat >>> 6 % 256 &&& 31) (m := 192)
    omega
  · simp only [String.utf8EncodeChar_eq_cons_cons_cons h] at hlt
    simp at hlt
    have := Nat.right_le_or (n := c.toNat >>> 12 % 256 &&& 15) (m := 224)
    omega
  · simp only [String.utf8EncodeChar_eq_cons_cons_cons_cons h] at hlt
    simp at hlt
    have := Nat.right_le_or (n := c.toNat >>> 18 % 256 &&& 7) (m := 240)
    omega

theorem utf8EncodeChar_byte_lt128 {c : Char} {i : Nat}
    (hi : i < (String.utf8EncodeChar c).length)
    (hlt : ((String.utf8EncodeChar c)[i]'hi).toNat < 128) :
    i = 0 ∧ c.utf8Size = 1 ∧ ((String.utf8EncodeChar c)[i]'hi) = c.val.toUInt8 := by
  have hi0 := index_zero_of_toNat_lt128 hi hlt
  have hs1 : c.utf8Size = 1 := by
    by_cases hs : c.utf8Size = 1
    · exact hs
    · exact (size_one_of_size_ne_one_and_lt128 hi hlt hs).elim
  subst hi0
  refine ⟨rfl, hs1, ?_⟩
  simp [String.utf8EncodeChar_eq_singleton hs1]

theorem toUInt8_toNat_eq_of_utf8Size_one {c : Char} (h : c.utf8Size = 1) :
    c.val.toUInt8.toNat = c.toNat := by
  rw [UInt32.toNat_toUInt8]
  show c.val.toNat % 256 = c.val.toNat
  rw [Nat.mod_eq_of_lt]
  have h' : c.val.toNat ≤ 127 := by
    have hc := Char.utf8Size_eq_one_iff.mp h
    rw [UInt32.le_iff_toNat_le] at hc
    simpa using hc
  omega


theorem utf8EncodeChar_byte_raw {c : Char} (h20 : 0x20 ≤ c.toNat)
    (hq : c ≠ '"') (hb : c ≠ '\\') {i : Nat}
    (hi : i < (String.utf8EncodeChar c).length) :
    let v := (String.utf8EncodeChar c)[i]'hi
    v ≠ 0x22 ∧ v ≠ 0x5C ∧ ¬ v < 0x20 := by
  let v := (String.utf8EncodeChar c)[i]'hi
  change v ≠ 0x22 ∧ v ≠ 0x5C ∧ ¬ v < 0x20
  have h22 : (0x22 : UInt8).toNat = 34 := by decide
  have h5C : (0x5C : UInt8).toNat = 92 := by decide
  have h20u : (0x20 : UInt8).toNat = 32 := by decide
  have hqNat : ('"').toNat = 34 := by decide
  have hbNat : ('\\').toNat = 92 := by decide
  by_cases hlt : v.toNat < 128
  · obtain ⟨hi0, hs1, hveq⟩ := utf8EncodeChar_byte_lt128 hi hlt
    have hveqnat : v.toNat = c.toNat := by
      dsimp [v]
      rw [hveq, toUInt8_toNat_eq_of_utf8Size_one hs1]
    constructor
    · intro hv
      have hvnat : v.toNat = 34 := by rw [hv]; exact h22
      have hc : c.toNat = ('"').toNat := by omega
      exact hq (Char.toNat_inj.mp hc)
    · constructor
      · intro hv
        have hvnat : v.toNat = 92 := by rw [hv]; exact h5C
        have hc : c.toNat = ('\\').toNat := by omega
        exact hb (Char.toNat_inj.mp hc)
      · rw [UInt8.lt_iff_toNat_lt, h20u]
        omega
  · constructor
    · intro hv
      have hvnat : v.toNat = 34 := by rw [hv]; exact h22
      omega
    · constructor
      · intro hv
        have hvnat : v.toNat = 92 := by rw [hv]; exact h5C
        omega
      · rw [UInt8.lt_iff_toNat_lt, h20u]
        omega




theorem bt_left_assoc (pre body tail : ByteArray) (k : Nat) :
    bt (pre ++ body ++ tail) (pre.size + k) = bt (body ++ tail) k := by
  rw [ByteArray.append_assoc]
  rw [bt_append_right]

theorem bt_prefix (pre body : ByteArray) : bt (pre ++ body) pre.size = bt body 0 := by
  simpa using bt_append_right pre body 0

theorem extract_left_assoc (pre body tail : ByteArray) (a c : Nat) :
    (pre ++ body ++ tail).extract (pre.size + a) (pre.size + c) =
      (body ++ tail).extract a c := by
  rw [ByteArray.append_assoc]
  exact ByteArray.extract_append_size_add

theorem bt_singleton (b : UInt8) (tail : ByteArray) : bt ([b].toByteArray ++ tail) 0 = b := by
  have h1 : 0 < ([b].toByteArray).size := by simp
  rw [bt_of_lt (by rw [ByteArray.size_append]; omega)]
  rw [ByteArray.getElem_append_left h1]
  simp

theorem strGo_bytes (pre tail : ByteArray) (bs : List UInt8) (start : Nat)
    (acc : ByteArray) (saw : Bool) (fuel : Nat)
    (hbs : ∀ b ∈ bs, b ≠ 0x22 ∧ b ≠ 0x5C ∧ ¬ b < 0x20) :
    strGo (pre ++ bs.toByteArray ++ tail) (fuel + bs.length) pre.size start acc saw =
      strGo (pre ++ bs.toByteArray ++ tail) fuel (pre.size + bs.length) start acc saw := by
  induction bs generalizing pre fuel with
  | nil =>
      simp
  | cons b bs ih =>
      have hb := hbs b (by simp)
      have hrest : ∀ c ∈ bs, c ≠ 0x22 ∧ c ≠ 0x5C ∧ ¬ c < 0x20 := by
        intro c hc; exact hbs c (by simp [hc])
      have hcons : (b :: bs).toByteArray = [b].toByteArray ++ bs.toByteArray := by
        rw [← List.toByteArray_append]; rfl
      rw [hcons]
      rw [ByteArray.append_assoc (a := pre) (b := [b].toByteArray ++ bs.toByteArray) (c := tail)]
      rw [ByteArray.append_assoc (a := [b].toByteArray) (b := bs.toByteArray) (c := tail)]
      have hbt : bt (pre ++ ([b].toByteArray ++ (bs.toByteArray ++ tail))) pre.size = b := by
        rw [bt_prefix, bt_singleton]
      rw [show fuel + (b :: bs).length = (fuel + bs.length) + 1 by
        simp [Nat.add_assoc]]
      rw [strGo.eq_2]
      simp only [hbt, beq_iff_eq, hb.1, hb.2.1, hb.2.2, ite_false]
      rw [← ByteArray.append_assoc (a := pre) (b := [b].toByteArray) (c := bs.toByteArray ++ tail)]
      rw [← ByteArray.append_assoc (a := pre ++ [b].toByteArray) (b := bs.toByteArray) (c := tail)]
      have hstep := ih (pre := pre ++ [b].toByteArray) (fuel := fuel) hrest
      simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton] at hstep
      rw [hstep]
      simp [Nat.add_comm, Nat.add_left_comm]



theorem bt_prefixG (pre body : ByteArray) : bt (pre ++ body) pre.size = bt body 0 := by
  simpa using bt_append_right pre body 0

theorem bt_preG (pre body : ByteArray) (k : Nat) : bt (pre ++ body) (pre.size + k) = bt body k := by
  simpa using bt_append_right pre body k

theorem strGo_escape2 (pre tail : ByteArray) (e v : UInt8) (start : Nat)
    (acc : ByteArray) (saw : Bool) (fuel : Nat)
    (h : (e = 0x62 ∧ v = 0x08) ∨ (e = 0x74 ∧ v = 0x09) ∨
         (e = 0x6E ∧ v = 0x0A) ∨ (e = 0x66 ∧ v = 0x0C) ∨
         (e = 0x72 ∧ v = 0x0D) ∨ (e = 0x22 ∧ v = 0x22) ∨
         (e = 0x5C ∧ v = 0x5C)) :
    strGo (pre ++ ([0x5C, e].toByteArray) ++ tail) (fuel + 1) pre.size start acc saw =
      strGo (pre ++ ([0x5C, e].toByteArray) ++ tail) fuel (pre.size + 2) (pre.size + 2)
        ((if saw then acc ++ (pre ++ ([0x5C, e].toByteArray) ++ tail).extract start pre.size
          else (pre ++ ([0x5C, e].toByteArray) ++ tail).extract start pre.size).push v) true := by
  rcases h with ⟨he, hv⟩ | ⟨he, hv⟩ | ⟨he, hv⟩ | ⟨he, hv⟩ |
    ⟨he, hv⟩ | ⟨he, hv⟩ | ⟨he, hv⟩
  all_goals
    subst v
    have hbt1 : bt (pre ++ ([0x5C, e].toByteArray ++ tail)) pre.size = 0x5C := by
      rw [bt_prefixG]
      have hsz : 0 < ([0x5C, e].toByteArray ++ tail).size := by
        rw [ByteArray.size_append]; simp; omega
      rw [bt_of_lt hsz]
      simp
    have hbt2 : bt (pre ++ ([0x5C, e].toByteArray ++ tail)) (pre.size + 1) = e := by
      rw [bt_preG]
      have hsz : 1 < ([0x5C, e].toByteArray ++ tail).size := by
        rw [ByteArray.size_append]; simp; omega
      rw [bt_of_lt hsz]
      simp
    subst e
    rw [ByteArray.append_assoc, strGo.eq_2]
    simp [hbt1, hbt2]



theorem bt_list_at (pre tail : ByteArray) (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    bt (pre ++ (bs.toByteArray ++ tail)) (pre.size + k) = bs[k] := by
  rw [bt_preG]
  rw [bt_of_lt (by rw [ByteArray.size_append]; simp; omega)]
  rw [ByteArray.getElem_append_left (by simpa using hk)]
  simp

theorem strGo_escapeU (pre tail : ByteArray) (b1 b2 : UInt8) (start : Nat)
    (acc : ByteArray) (saw : Bool) (fuel : Nat)
    (h1ne : hexDigitVal b1 ≠ 0xFF) (h2ne : hexDigitVal b2 ≠ 0xFF)
    (hlt : hexDigitVal b1 * 0x10 + hexDigitVal b2 < 0x20)
    (hne8 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x08)
    (hne9 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x09)
    (hne10 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0A)
    (hne12 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0C)
    (hne13 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0D) :
    strGo (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray) ++ tail)
        (fuel + 1) pre.size start acc saw =
      strGo (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray) ++ tail)
        fuel (pre.size + 6) (pre.size + 6)
        ((if saw then acc ++ (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray) ++ tail).extract start pre.size
          else (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray) ++ tail).extract start pre.size).push
          (hexDigitVal b1 * 0x10 + hexDigitVal b2)) true := by
  have hbt0 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) pre.size = 0x5C :=
    bt_list_at pre tail _ 0 (by simp)
  have hbt1 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) (pre.size + 1) = 0x75 :=
    bt_list_at pre tail _ 1 (by simp)
  have hbt2 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) (pre.size + 2) = 0x30 :=
    bt_list_at pre tail _ 2 (by simp)
  have hbt3 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) (pre.size + 3) = 0x30 :=
    bt_list_at pre tail _ 3 (by simp)
  have hbt4 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) (pre.size + 4) = b1 :=
    bt_list_at pre tail _ 4 (by simp)
  have hbt5 : bt (pre ++ ([0x5C, 0x75, 0x30, 0x30, b1, b2].toByteArray ++ tail)) (pre.size + 5) = b2 :=
    bt_list_at pre tail _ 5 (by simp)
  rw [ByteArray.append_assoc, strGo.eq_2]
  simp only [hbt0, hbt1, hbt2, hbt3, hbt4, hbt5, beq_iff_eq]
  simp [h1ne, h2ne, hlt, hne8, hne9, hne10, hne12, hne13]






theorem strGo_escape_simple_body (pre tail : ByteArray) (cs : List Char) (e v : UInt8)
    (start : Nat) (acc : ByteArray) (saw : Bool) (fuel : Nat)
    (hbody : cs.utf8Encode = ([0x5C, e] : List UInt8).toByteArray)
    (hsimple : (e = 0x62 ∧ v = 0x08) ∨ (e = 0x74 ∧ v = 0x09) ∨
         (e = 0x6E ∧ v = 0x0A) ∨ (e = 0x66 ∧ v = 0x0C) ∨
         (e = 0x72 ∧ v = 0x0D) ∨ (e = 0x22 ∧ v = 0x22) ∨
         (e = 0x5C ∧ v = 0x5C)) :
    strGo (pre ++ cs.utf8Encode ++ tail) (fuel + 1) pre.size start acc saw =
      strGo (pre ++ cs.utf8Encode ++ tail) fuel (pre.size + 2) (pre.size + 2)
        ((if saw then acc ++ (pre ++ cs.utf8Encode ++ tail).extract start pre.size
          else (pre ++ cs.utf8Encode ++ tail).extract start pre.size).push v) true := by
  have h := strGo_escape2 pre tail e v start acc saw fuel hsimple
  simpa [hbody] using h




theorem bt_singleton2 (b : UInt8) (tail : ByteArray) : bt ([b].toByteArray ++ tail) 0 = b := by
  have h1 : 0 < ([b].toByteArray).size := by simp
  rw [bt_of_lt (by rw [ByteArray.size_append]; omega)]
  rw [ByteArray.getElem_append_left h1]
  simp

theorem toUInt8_toNat_eq_of_utf8Size_one2 {c : Char} (h : c.utf8Size = 1) :
    c.val.toUInt8.toNat = c.toNat := by
  rw [UInt32.toNat_toUInt8]
  show c.val.toNat % 256 = c.val.toNat
  rw [Nat.mod_eq_of_lt]
  have h' : c.val.toNat ≤ 127 := by
    have hc := Char.utf8Size_eq_one_iff.mp h
    rw [UInt32.le_iff_toNat_le] at hc
    simpa using hc
  omega

theorem char_val_toUInt8_eq_ofNat {c : Char} (h : c.toNat < 256) :
    c.val.toUInt8 = UInt8.ofNat c.toNat := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, UInt8.toNat_ofNat_of_lt' h]
  show c.val.toNat % 256 = c.val.toNat
  have h' : c.val.toNat < 256 := h
  rw [Nat.mod_eq_of_lt h']

theorem u8_ext_eq_ofNat {a : UInt8} {n : Nat} (hn : n < 256) (h : a.toNat = n) :
    a = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [h, UInt8.toNat_ofNat_of_lt' hn]

theorem hexDigitVal_ascii (x : Nat) (hx : x < 128) :
    hexDigitVal (UInt8.ofNat x) =
      if 0x30 ≤ x ∧ x ≤ 0x39 then UInt8.ofNat (x - 0x30)
      else if 0x41 ≤ x ∧ x ≤ 0x46 then UInt8.ofNat (x - 0x37)
      else 0xFF := by
  have hx256 : x < 256 := by omega
  have hxnat : (UInt8.ofNat x).toNat = x := UInt8.toNat_ofNat_of_lt' hx256
  have h30 : (0x30 : UInt8).toNat = 48 := by decide
  have h37 : (0x37 : UInt8).toNat = 55 := by decide
  have h39 : (0x39 : UInt8).toNat = 57 := by decide
  have h41 : (0x41 : UInt8).toNat = 65 := by decide
  have h46 : (0x46 : UInt8).toNat = 70 := by decide
  by_cases h1 : 0x30 ≤ x ∧ x ≤ 0x39
  · have hle : (0x30 : UInt8) ≤ UInt8.ofNat x := by
      rw [UInt8.le_iff_toNat_le, hxnat, h30]; exact h1.1
    have hle2 : UInt8.ofNat x ≤ (0x39 : UInt8) := by
      rw [UInt8.le_iff_toNat_le, hxnat, h39]; exact h1.2
    simp only [hexDigitVal]
    rw [ite_eq_left (by simp [hle, hle2])]
    simp only [h1]
    exact u8_ext_eq_ofNat (by omega) (by rw [UInt8.toNat_sub_of_le _ _ hle, hxnat, h30])
  · have hnot1 : ¬ ((0x30 : UInt8) ≤ UInt8.ofNat x ∧ UInt8.ofNat x ≤ 0x39) := by
      rintro ⟨hA, hB⟩
      apply h1
      constructor
      · rw [UInt8.le_iff_toNat_le, hxnat, h30] at hA; exact hA
      · rw [UInt8.le_iff_toNat_le, hxnat, h39] at hB; exact hB
    by_cases h2 : 0x41 ≤ x ∧ x ≤ 0x46
    · have hle : (0x41 : UInt8) ≤ UInt8.ofNat x := by
        rw [UInt8.le_iff_toNat_le, hxnat, h41]; exact h2.1
      have hle37 : (0x37 : UInt8) ≤ UInt8.ofNat x := by
        rw [UInt8.le_iff_toNat_le, hxnat, h37]; omega
      have hle2 : UInt8.ofNat x ≤ (0x46 : UInt8) := by
        rw [UInt8.le_iff_toNat_le, hxnat, h46]; exact h2.2
      simp only [hexDigitVal]
      rw [ite_eq_right (by simp [hnot1])]
      rw [ite_eq_left (by simp [hle, hle2])]
      simp only [h1, h2, ite_false]
      exact u8_ext_eq_ofNat (by omega) (by rw [UInt8.toNat_sub_of_le _ _ hle37, hxnat, h37])
    · have hnot2 : ¬ ((0x41 : UInt8) ≤ UInt8.ofNat x ∧ UInt8.ofNat x ≤ 0x46) := by
        rintro ⟨hA, hB⟩
        apply h2
        constructor
        · rw [UInt8.le_iff_toNat_le, hxnat, h41] at hA; exact hA
        · rw [UInt8.le_iff_toNat_le, hxnat, h46] at hB; exact hB
      simp only [hexDigitVal]
      rw [ite_eq_right (by simp [hnot1])]
      rw [ite_eq_right (by simp [hnot2])]
      simp only [h1, h2, ite_false]

theorem hexDigitVal_hexDigit (n : Nat) (h : n < 16) :
    hexDigitVal (bt ((String.utf8EncodeChar (hexDigit n)).toByteArray) 0) = UInt8.ofNat n := by
  have hn1 : (hexDigit n).utf8Size = 1 := by
    rw [Char.utf8Size_eq_one_iff]
    unfold hexDigit
    split <;> rename_i hn
    · change (Char.ofNat (48 + n)).val.toNat ≤ (127 : UInt32).toNat
      change (Char.ofNat (48 + n)).toNat ≤ 127
      rw [Char.toNat_ofNat_isValid (by omega)]; omega
    · change (Char.ofNat (55 + n)).val.toNat ≤ (127 : UInt32).toNat
      change (Char.ofNat (55 + n)).toNat ≤ 127
      rw [Char.toNat_ofNat_isValid (by omega)]; omega
  have hbteq : bt ((String.utf8EncodeChar (hexDigit n)).toByteArray) 0 = (hexDigit n).val.toUInt8 := by
    rw [String.utf8EncodeChar_eq_singleton hn1]
    simpa using bt_singleton2 (hexDigit n).val.toUInt8 ByteArray.empty
  rw [hbteq]
  have hsmall : (hexDigit n).toNat < 256 := by
    unfold hexDigit
    split <;> rename_i hn
    · rw [Char.toNat_ofNat_isValid (by omega)]; omega
    · rw [Char.toNat_ofNat_isValid (by omega)]; omega
  have hsmall128 : (hexDigit n).toNat < 128 := by
    unfold hexDigit
    split <;> rename_i hn
    · rw [Char.toNat_ofNat_isValid (by omega)]; omega
    · rw [Char.toNat_ofNat_isValid (by omega)]; omega
  rw [char_val_toUInt8_eq_ofNat hsmall]
  rw [hexDigitVal_ascii (hexDigit n).toNat hsmall128]
  unfold hexDigit
  split <;> rename_i hn
  · have hc : (Char.ofNat (48 + n)).toNat = 48 + n := Char.toNat_ofNat_isValid (by omega)
    rw [hc]
    have hcon : 0x30 ≤ 48 + n ∧ 48 + n ≤ 0x39 := by omega
    simp [hcon]
  · have hc : (Char.ofNat (55 + n)).toNat = 55 + n := Char.toNat_ofNat_isValid (by omega)
    rw [hc]
    have hcon1 : ¬ (0x30 ≤ 55 + n ∧ 55 + n ≤ 0x39) := by omega
    have hcon2 : 0x41 ≤ 55 + n ∧ 55 + n ≤ 0x46 := by omega
    simp [hcon1, hcon2]



theorem hexDigit_utf8Size_one (n : Nat) (h : n < 16) : (hexDigit n).utf8Size = 1 := by
  rw [Char.utf8Size_eq_one_iff]
  unfold hexDigit
  split <;> rename_i hn
  · change (Char.ofNat (48 + n)).val.toNat ≤ (127 : UInt32).toNat
    change (Char.ofNat (48 + n)).toNat ≤ 127
    rw [Char.toNat_ofNat_isValid (by omega)]; omega
  · change (Char.ofNat (55 + n)).val.toNat ≤ (127 : UInt32).toNat
    change (Char.ofNat (55 + n)).toNat ≤ 127
    rw [Char.toNat_ofNat_isValid (by omega)]; omega

theorem hexDigit_byte_eq (n : Nat) (h : n < 16) :
    bt ((String.utf8EncodeChar (hexDigit n)).toByteArray) 0 = (hexDigit n).val.toUInt8 := by
  have hs := hexDigit_utf8Size_one n h
  rw [String.utf8EncodeChar_eq_singleton hs]
  simpa using bt_singleton2 (hexDigit n).val.toUInt8 ByteArray.empty

theorem hexDigitVal_pair (n : Nat) (h : n < 32) :
    hexDigitVal ((hexDigit (n / 16 % 16)).val.toUInt8) * 0x10 +
      hexDigitVal ((hexDigit (n % 16)).val.toUInt8) = UInt8.ofNat n := by
  have hhi : n / 16 % 16 < 16 := by omega
  have hlo : n % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [show hexDigitVal ((hexDigit (n / 16 % 16)).val.toUInt8) =
      hexDigitVal (bt ((String.utf8EncodeChar (hexDigit (n / 16 % 16))).toByteArray) 0) by
        rw [hexDigit_byte_eq (n / 16 % 16) hhi],
      show hexDigitVal ((hexDigit (n % 16)).val.toUInt8) =
      hexDigitVal (bt ((String.utf8EncodeChar (hexDigit (n % 16))).toByteArray) 0) by
        rw [hexDigit_byte_eq (n % 16) hlo]]
  rw [hexDigitVal_hexDigit (n / 16 % 16) hhi, hexDigitVal_hexDigit (n % 16) hlo]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_add, UInt8.toNat_mul,
    show (0x10 : UInt8).toNat = 16 by decide,
    UInt8.toNat_ofNat_of_lt' (by omega : n / 16 % 16 < 256),
    UInt8.toNat_ofNat_of_lt' (by omega : n % 16 < 256),
    UInt8.toNat_ofNat_of_lt' (by omega : n < 256)]
  have hdiv : n / 16 % 16 = n / 16 := by omega
  rw [hdiv]
  have hdecomp : n / 16 * 16 + n % 16 = n := by
    have := Nat.div_add_mod n 16
    rw [Nat.mul_comm] at this
    exact this
  have hlt256 : n / 16 * 16 + n % 16 < 256 := by omega
  rw [Nat.mod_eq_of_lt (by omega : n / 16 * 16 < 256),
    Nat.mod_eq_of_lt hlt256]
  omega




theorem utf8Encode_ascii_list (cs : List Char) (hs : ∀ c ∈ cs, c.utf8Size = 1) :
    cs.utf8Encode = (cs.map (fun c => c.val.toUInt8)).toByteArray := by
  induction cs with
  | nil => simp [List.utf8Encode]; rfl
  | cons c cs ih =>
      have hc : c.utf8Size = 1 := hs c (by simp)
      have hcs : ∀ d ∈ cs, d.utf8Size = 1 := by
        intro d hd; exact hs d (by simp [hd])
      rw [List.utf8Encode_cons, List.utf8Encode_singleton,
        String.utf8EncodeChar_eq_singleton hc, ih hcs]
      rw [← List.toByteArray_append]
      rfl


theorem ascii_list_utf8Encode_size (cs : List Char) (hs : ∀ c ∈ cs, c.utf8Size = 1) :
    cs.utf8Encode.size = cs.length := by
  rw [utf8Encode_ascii_list cs hs]
  simp [List.size_toByteArray]

theorem escapeChar_control_size (c : Char)
    (hq : c ≠ '"') (hb : c ≠ '\\')
    (h8 : c ≠ '\x08') (h9 : c ≠ '\x09') (h10 : c ≠ '\x0A')
    (h12 : c ≠ '\x0C') (h13 : c ≠ '\x0D')
    (hctrl : c.toNat < 0x20) : (escapeChar c).utf8Encode.size = 6 := by
  unfold escapeChar
  rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h12, ite_eq_right h13,
    ite_eq_left hctrl]
  rw [ascii_list_utf8Encode_size]
  · rfl
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact hexDigit_utf8Size_one (c.toNat / 16 % 16) (by omega) |
      exact hexDigit_utf8Size_one (c.toNat % 16) (Nat.mod_lt _ (by decide))

theorem strGo_escape_control (pre tail : ByteArray) (c : Char) (start : Nat)
    (acc : ByteArray) (saw : Bool) (fuel : Nat)
    (_hq : c ≠ '"') (_hb : c ≠ '\\')
    (h8 : c ≠ '\x08') (h9 : c ≠ '\x09') (h10 : c ≠ '\x0A')
    (h12 : c ≠ '\x0C') (h13 : c ≠ '\x0D')
    (hctrl : c.toNat < 0x20) :
    strGo (pre ++ (['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] : List Char).utf8Encode ++ tail) (fuel + 1) pre.size start acc saw =
      strGo (pre ++ (['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] : List Char).utf8Encode ++ tail) fuel
        (pre.size + 6)
        (pre.size + 6)
        ((if saw then acc ++ (pre ++ (['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] : List Char).utf8Encode ++ tail).extract start pre.size
          else (pre ++ (['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] : List Char).utf8Encode ++ tail).extract start pre.size).push c.val.toUInt8) true := by
  let hi := c.toNat / 16 % 16
  let lo := c.toNat % 16
  have hhi : hi < 16 := by omega
  have hlo : lo < 16 := by
    dsimp [lo]; exact Nat.mod_lt _ (by decide)
  have hbody : (['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] : List Char).utf8Encode =
      ([0x5C, 0x75, 0x30, 0x30, (hexDigit hi).val.toUInt8,
        (hexDigit lo).val.toUInt8] : List UInt8).toByteArray := by
    rw [utf8Encode_ascii_list]
    · rfl
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | decide | exact hexDigit_utf8Size_one hi hhi | exact hexDigit_utf8Size_one lo hlo
  rw [hbody]
  let b1 := (hexDigit hi).val.toUInt8
  let b2 := (hexDigit lo).val.toUInt8
  have hv : hexDigitVal b1 * 0x10 + hexDigitVal b2 = UInt8.ofNat c.toNat := by
    dsimp [b1, b2, hi, lo]
    exact hexDigitVal_pair c.toNat hctrl
  have hb1 : hexDigitVal b1 = UInt8.ofNat hi := by
    dsimp [b1]
    change hexDigitVal ((hexDigit hi).val.toUInt8) = UInt8.ofNat hi
    rw [← hexDigit_byte_eq hi hhi]
    exact hexDigitVal_hexDigit hi hhi
  have hb2 : hexDigitVal b2 = UInt8.ofNat lo := by
    dsimp [b2]
    change hexDigitVal ((hexDigit lo).val.toUInt8) = UInt8.ofNat lo
    rw [← hexDigit_byte_eq lo hlo]
    exact hexDigitVal_hexDigit lo hlo
  have h1ne : hexDigitVal b1 ≠ 0xFF := by
    rw [hb1]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : hi < 256),
      show (0xFF : UInt8).toNat = 255 by decide] at this
    omega
  have h2ne : hexDigitVal b2 ≠ 0xFF := by
    rw [hb2]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : lo < 256),
      show (0xFF : UInt8).toNat = 255 by decide] at this
    omega
  have hlt : hexDigitVal b1 * 0x10 + hexDigitVal b2 < 0x20 := by
    rw [hv, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x20 : UInt8).toNat = 32 by decide]
    omega
  have h8nat : ('\x08').toNat = 8 := by decide
  have h9nat : ('\x09').toNat = 9 := by decide
  have h10nat : ('\x0A').toNat = 10 := by decide
  have h12nat : ('\x0C').toNat = 12 := by decide
  have h13nat : ('\x0D').toNat = 13 := by decide
  have hne8 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x08 := by
    rw [hv]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x08 : UInt8).toNat = 8 by decide] at this
    exact h8 (Char.toNat_inj.mp (by omega))
  have hne9 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x09 := by
    rw [hv]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x09 : UInt8).toNat = 9 by decide] at this
    exact h9 (Char.toNat_inj.mp (by omega))
  have hne10 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0A := by
    rw [hv]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x0A : UInt8).toNat = 10 by decide] at this
    exact h10 (Char.toNat_inj.mp (by omega))
  have hne12 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0C := by
    rw [hv]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x0C : UInt8).toNat = 12 by decide] at this
    exact h12 (Char.toNat_inj.mp (by omega))
  have hne13 : hexDigitVal b1 * 0x10 + hexDigitVal b2 ≠ 0x0D := by
    rw [hv]
    intro hh
    have := congrArg UInt8.toNat hh
    rw [UInt8.toNat_ofNat_of_lt' (by omega : c.toNat < 256),
      show (0x0D : UInt8).toNat = 13 by decide] at this
    exact h13 (Char.toNat_inj.mp (by omega))
  have hv' : UInt8.ofNat hi * 0x10 + UInt8.ofNat lo = UInt8.ofNat c.toNat := by
    rw [← hb1, ← hb2]
    exact hv
  have hpush : hexDigitVal ((hexDigit hi).toUInt8) * 0x10 +
      hexDigitVal ((hexDigit lo).toUInt8) = c.toUInt8 := by
    change hexDigitVal ((hexDigit hi).val.toUInt8) * 0x10 +
      hexDigitVal ((hexDigit lo).val.toUInt8) = c.val.toUInt8
    rw [hb1, hb2, hv', char_val_toUInt8_eq_ofNat (by omega : c.toNat < 256)]
  have h := strGo_escapeU pre tail b1 b2 start acc saw fuel h1ne h2ne hlt hne8 hne9 hne10 hne12 hne13
  simpa [b1, b2, hpush] using h

set_option maxHeartbeats 1000000 in
theorem strGo_escape_any (pre tail : ByteArray) (c : Char) (start : Nat)
    (acc : ByteArray) (saw : Bool) (fuel : Nat) (hEsc : escapeChar c ≠ [c]) :
    strGo (pre ++ (escapeChar c).utf8Encode ++ tail) (fuel + 1) pre.size start acc saw =
      strGo (pre ++ (escapeChar c).utf8Encode ++ tail) fuel
        (pre.size + (escapeChar c).utf8Encode.size)
        (pre.size + (escapeChar c).utf8Encode.size)
        ((if saw then acc ++ (pre ++ (escapeChar c).utf8Encode ++ tail).extract start pre.size
          else (pre ++ (escapeChar c).utf8Encode ++ tail).extract start pre.size).push c.val.toUInt8) true := by
  by_cases hq : c = '"'
  · subst c
    simp [escapeChar]
    try rw [show (['\\','"'] : List Char).utf8Encode.size = 2 by decide]
    simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','"'] : List Char) 0x22 0x22 start acc saw fuel (by decide) (by decide)
  · by_cases hb : c = '\\'
    · subst c
      simp [escapeChar]
      try rw [show (['\\','\\'] : List Char).utf8Encode.size = 2 by decide]
      simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','\\'] : List Char) 0x5C 0x5C start acc saw fuel (by decide) (by decide)
    · by_cases h8 : c = '\x08'
      · subst c
        simp [escapeChar]
        try rw [show (['\\','b'] : List Char).utf8Encode.size = 2 by decide]
        simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','b'] : List Char) 0x62 0x08 start acc saw fuel (by decide) (by decide)
      · by_cases h9 : c = '\t'
        · subst c
          simp [escapeChar]
          try rw [show (['\\','t'] : List Char).utf8Encode.size = 2 by decide]
          simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','t'] : List Char) 0x74 0x09 start acc saw fuel (by decide) (by decide)
        · by_cases h10 : c = '\n'
          · subst c
            simp [escapeChar]
            try rw [show (['\\','n'] : List Char).utf8Encode.size = 2 by decide]
            simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','n'] : List Char) 0x6E 0x0A start acc saw fuel (by decide) (by decide)
          · by_cases h12 : c = '\x0c'
            · subst c
              simp [escapeChar]
              try rw [show (['\\','f'] : List Char).utf8Encode.size = 2 by decide]
              simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','f'] : List Char) 0x66 0x0C start acc saw fuel (by decide) (by decide)
            · by_cases h13 : c = '\x0d'
              · subst c
                simp [escapeChar]
                try rw [show (['\\','r'] : List Char).utf8Encode.size = 2 by decide]
                simpa [escapeChar] using strGo_escape_simple_body pre tail (['\\','r'] : List Char) 0x72 0x0D start acc saw fuel (by decide) (by decide)
              · by_cases hctrl : c.toNat < 0x20
                · have hesc : escapeChar c = ['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16), hexDigit (c.toNat % 16)] := by
                    unfold escapeChar
                    rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h12, ite_eq_right h13, ite_eq_left hctrl]
                  rw [escapeChar_control_size c hq hb h8 h9 h10 h12 h13 hctrl, hesc]
                  exact strGo_escape_control pre tail c start acc saw fuel hq hb h8 h9 h10 h12 h13 hctrl
                · exfalso
                  apply hEsc
                  unfold escapeChar
                  rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h12, ite_eq_right h13, ite_eq_right hctrl]
end LeanJson.Fast
namespace LeanJson.Fast

theorem String.toUTF8_ofList' (l : List Char) : (String.ofList l).toUTF8 = l.utf8Encode := by
  rw [String.toUTF8, String.toByteArray_ofList]

theorem extract_mid (a b c : ByteArray) :
    ((a ++ b) ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.append_assoc]
  have h := ByteArray.extract_append_size_add (a := a) (b := b ++ c) (i := 0) (j := b.size)
  simpa [ByteArray.extract_append_size_left, ByteArray.extract_zero_size] using h

theorem escapeChars_append' (a b : List Char) :
    escapeChars (a ++ b) = escapeChars a ++ escapeChars b := by
  induction a with
  | nil => simp [escapeChars]
  | cons c cs ih => simp [escapeChars, ih, List.append_assoc]

theorem escapeChar_utf8Size_one_of_ne_singleton {c : Char} (h : escapeChar c ≠ [c]) :
    c.utf8Size = 1 := by
  by_cases hq : c = '"'
  · subst c; decide
  · by_cases hb : c = '\\'
    · subst c; decide
    · by_cases h8 : c = '\x08'
      · subst c; decide
      · by_cases h9 : c = '\t'
        · subst c; decide
        · by_cases h10 : c = '\n'
          · subst c; decide
          · by_cases h12 : c = '\x0c'
            · subst c; decide
            · by_cases h13 : c = '\x0d'
              · subst c; decide
              · by_cases hctrl : c.toNat < 0x20
                · rw [Char.utf8Size_eq_one_iff, UInt32.le_iff_toNat_le]
                  change c.toNat ≤ 127
                  omega
                · exfalso
                  apply h
                  unfold escapeChar
                  rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h12,
                    ite_eq_right h13, ite_eq_right hctrl]

end LeanJson.Fast

namespace LeanJson.Fast


theorem utf8Encode_cons_size (c : Char) (l : List Char) :
    (c :: l).utf8Encode.size = c.utf8Size + l.utf8Encode.size := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.size_append,
    List.size_toByteArray, String.length_utf8EncodeChar]

theorem escapeChar_eq_singleton_imp {c : Char} (h : escapeChar c = [c]) :
    c ≠ '"' ∧ c ≠ '\\' ∧ 0x20 ≤ c.toNat := by
  have hq : c ≠ '"' := by
    intro hc; subst c
    have : escapeChar '"' ≠ ['"'] := by decide
    exact this h
  have hb : c ≠ '\\' := by
    intro hc; subst c
    have : escapeChar '\\' ≠ ['\\'] := by decide
    exact this h
  have h20 : 0x20 ≤ c.toNat := by
    by_cases hlt : c.toNat < 0x20
    · exfalso
      have h8 : ¬ c = '\x08' := by
        intro hc; subst c; simp [escapeChar] at h
      have h9 : ¬ c = '\t' := by
        intro hc; subst c; simp [escapeChar] at h
      have h10 : ¬ c = '\n' := by
        intro hc; subst c; simp [escapeChar] at h
      have h12 : ¬ c = '\x0c' := by
        intro hc; subst c; simp [escapeChar] at h
      have h13 : ¬ c = '\x0d' := by
        intro hc; subst c; simp [escapeChar] at h
      have hesc : escapeChar c = ['\\', 'u', '0', '0', hexDigit (c.toNat / 16 % 16),
          hexDigit (c.toNat % 16)] := by
        unfold escapeChar
        rw [ite_eq_right hq, ite_eq_right hb, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h12, ite_eq_right h13,
          ite_eq_left hlt]
      rw [hesc] at h
      simp at h
    · omega
  exact ⟨hq, hb, h20⟩

end LeanJson.Fast
