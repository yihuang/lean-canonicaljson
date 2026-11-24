/-
  Structural scanner completeness for `Fast.scanFast` (in progress).

  `Fast.lean` reduces scanner completeness to `scanFast_render`: the raw byte
  scanner accepts the canonical rendering of every well-formed `Json` value.
  The number fragment is `FastNumberProof.num_render_go` and the string fragment
  is `FastStringProof.strAt_render`; this file is to supply the structural
  fragment (`val`/`arrGo`/`objGo`).

  What is proved here:

  * the byte-level shape and size of every canonical rendering
    (`rb_null/rb_true/rb_false/rb_str/rb_arr/rb_obj`, `size_rb_*`,
    `elems_*_utf8`, `members_*_utf8`, `kv_chars_utf8`, `size_elems_*`,
    `size_members_*`, `size_kv_chars`, `encodeString_utf8`);
  * the fuel accounting for the structural loops: `valFuel`, `elemsFuelB`,
    `membersFuelB` (defined from rendering sizes, so the loops get enough fuel
    per level) and the quadratic bound `valFuel_le : valFuel j ≤ 2 * size + 6`;
  * index-generic scanner steps: `frac_end_at` (a fraction reader that stops
    without a decimal point, at an arbitrary index) and `num_digit_end_at` (a
    digit run followed by a delimiter);
  * reading bounds and carry/test facts for the number readers
    (`digitsGo_snd_ge`, `frac_snd_ge`, `num_snd_ge`, `isDigit_false_lt`,
    `not_digit_beq_30`, `not_digit_range`).

  Also proved: the number fragment for an *embedded* number,
  `num_render_go_tail` (the reader on `pre ++ renderBytes (.num n) ++ post`
  where `post` starts with a delimiter), via the agreement lemmas
  `digitsGo_congr`/`frac_congr`/`num_congr`; and the induction motives
  `ValOk`/`ElemsOk`/`MembersOk` together with the stop conditions
  (`StopByte`, `StopOk`, `stopOk_empty`, `stopOk_cons`).

  What remains:

  1. `Num.chars_head`: the first character of `n.chars` is `-` or a decimal
     digit (needed to show that `val` takes its number branch).  For `.int` use
     `intChars_eq`/`toDigits_decomp`; for `.dec` use `decMagChars_eq` (leading
     digit of the `take`, or the padding `'0'`).
  2. The mutual `Json.rec` induction with motives `ValOk`/`ElemsOk`/`MembersOk`
     giving `val_render_go_all` and the peeled-off `val_render_go`; the `.str`
     case uses `strAt_render`, the `.num` case uses `num_render_go_tail` (plus
     item 1), the `.arr`/`.obj` cases use the loop motives.
  3. `scanFast_render`: `valFuel_le` gives `valFuel j ≤ scanFuel size - 1`, then
     `val_render_go` (with `stopOk_empty` at the top level) and `scanFast`'s
     final index check.

  No `sorry`/`admit`/`axiom`.
-/
import LeanJson.FastStringProof
import LeanJson.FastNumberProof

namespace LeanJson.Fast

/-! ## Byte shapes of canonical renderings -/

theorem renderBytes_chars (j : Json) : renderBytes j = j.chars.utf8Encode := by
  rw [renderBytes_eq, Json.renderBytes_eq_utf8Encode]

theorem size_utf8Encode_singleton_of_toNat_lt {c : Char} (h : c.toNat < 128) :
    ([c].utf8Encode).size = 1 := by
  rw [byte_size_singleton, utf8Size_one_of_toNat_le (by omega)]

theorem cons_utf8_byte (c : Char) (b : UInt8) (hc : c.toNat < 128) (hb : c.val.toUInt8 = b)
    (ds : List Char) :
    (c :: ds).utf8Encode = ([b] : List UInt8).toByteArray ++ ds.utf8Encode := by
  rw [utf8Encode_cons_eq c ds (utf8Size_one_of_toNat_le (by omega)), ← hb]

theorem singleton_utf8_byte (c : Char) (b : UInt8) (hc : c.toNat < 128) (hb : c.val.toUInt8 = b) :
    ([c].utf8Encode) = ([b] : List UInt8).toByteArray := by
  rw [show ([c] : List Char) = c :: [] from rfl, cons_utf8_byte c b hc hb []]
  exact ByteArray.append_empty

theorem encodeString_utf8 (s : JStr) :
    (encodeString s).utf8Encode =
      (['"'].utf8Encode) ++ (escapeChars s.toList).utf8Encode ++ (['"'].utf8Encode) := by
  unfold encodeString
  rw [List.utf8Encode_cons, List.utf8Encode_append, ByteArray.append_assoc]

theorem rb_null : renderBytes (.null) = ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).toByteArray := by
  rw [renderBytes_chars, Json.chars.eq_1]
  decide

theorem rb_true :
    renderBytes (.bool true) = ([0x74, 0x72, 0x75, 0x65] : List UInt8).toByteArray := by
  rw [renderBytes_chars, Json.chars.eq_2]
  decide

theorem rb_false :
    renderBytes (.bool false) = ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).toByteArray := by
  rw [renderBytes_chars, Json.chars.eq_3]
  decide

theorem rb_str (s : JStr) :
    renderBytes (.str s) =
      (['"'].utf8Encode) ++ (escapeChars s.toList).utf8Encode ++ (['"'].utf8Encode) := by
  rw [renderBytes_chars, Json.chars.eq_5, encodeString_utf8]

theorem rb_arr (xs : List Json) :
    renderBytes (.arr xs) =
      ([0x5B] : List UInt8).toByteArray ++ (elemsChars xs).utf8Encode ++
        ([0x5D] : List UInt8).toByteArray := by
  rw [renderBytes_chars, Json.chars.eq_6, List.utf8Encode_append,
    cons_utf8_byte '[' 0x5B (by decide) (by decide), singleton_utf8_byte ']' 0x5D (by decide) (by decide),
    ByteArray.append_assoc]

theorem rb_obj (kvs : List KV) :
    renderBytes (.obj kvs) =
      ([0x7B] : List UInt8).toByteArray ++ (membersChars kvs).utf8Encode ++
        ([0x7D] : List UInt8).toByteArray := by
  rw [renderBytes_chars, Json.chars.eq_7, List.utf8Encode_append,
    cons_utf8_byte '{' 0x7B (by decide) (by decide), singleton_utf8_byte '}' 0x7D (by decide) (by decide),
    ByteArray.append_assoc]

theorem elems_nil_utf8 : (elemsChars []).utf8Encode = ByteArray.empty := by
  rw [elemsChars.eq_1, List.utf8Encode_nil]

theorem elems_singleton_utf8 (x : Json) :
    (elemsChars [x]).utf8Encode = (Json.chars x).utf8Encode := by
  rw [elemsChars.eq_2]

theorem elems_cons_utf8 (x y : Json) (xs : List Json) :
    (elemsChars (x :: y :: xs)).utf8Encode =
      (Json.chars x).utf8Encode ++ ([0x2C] : List UInt8).toByteArray ++
        (elemsChars (y :: xs)).utf8Encode := by
  rw [elemsChars.eq_3, List.utf8Encode_append, cons_utf8_byte ',' 0x2C (by decide) (by decide),
    ByteArray.append_assoc]

theorem members_nil_utf8 : (membersChars []).utf8Encode = ByteArray.empty := by
  rw [membersChars.eq_1, List.utf8Encode_nil]

theorem members_singleton_utf8 (m : KV) :
    (membersChars [m]).utf8Encode = (KV.chars m).utf8Encode := by
  rw [membersChars.eq_2]

theorem members_cons_utf8 (m n : KV) (ms : List KV) :
    (membersChars (m :: n :: ms)).utf8Encode =
      (KV.chars m).utf8Encode ++ ([0x2C] : List UInt8).toByteArray ++
        (membersChars (n :: ms)).utf8Encode := by
  rw [membersChars.eq_3, List.utf8Encode_append, cons_utf8_byte ',' 0x2C (by decide) (by decide),
    ByteArray.append_assoc]

theorem kv_chars_utf8 (k : JStr) (v : Json) :
    (KV.chars (KV.mk k v)).utf8Encode =
      (encodeString k).utf8Encode ++ ([0x3A] : List UInt8).toByteArray ++
        (Json.chars v).utf8Encode := by
  rw [KV.chars.eq_1, List.utf8Encode_append, cons_utf8_byte ':' 0x3A (by decide) (by decide),
    ByteArray.append_assoc]

/-! ## Sizes -/

theorem size_rb_null : (renderBytes (.null)).size = 4 := by
  rw [rb_null]
  decide

theorem size_rb_true : (renderBytes (.bool true)).size = 4 := by
  rw [rb_true]
  decide

theorem size_rb_false : (renderBytes (.bool false)).size = 5 := by
  rw [rb_false]
  decide

theorem size_rb_num (n : Num) : (renderBytes (.num n)).size = n.chars.utf8Encode.size := by
  rw [renderBytes_num]

theorem size_rb_str (s : JStr) :
    (renderBytes (.str s)).size = (escapeChars s.toList).utf8Encode.size + 2 := by
  rw [rb_str, ByteArray.size_append, ByteArray.size_append,
    size_utf8Encode_singleton_of_toNat_lt (c := '"') (by decide)]
  omega

theorem size_rb_arr (xs : List Json) :
    (renderBytes (.arr xs)).size = (elemsChars xs).utf8Encode.size + 2 := by
  rw [rb_arr, ByteArray.size_append, ByteArray.size_append,
    show (([0x5B] : List UInt8).toByteArray).size = 1 from rfl,
    show (([0x5D] : List UInt8).toByteArray).size = 1 from rfl]
  omega

theorem size_rb_obj (kvs : List KV) :
    (renderBytes (.obj kvs)).size = (membersChars kvs).utf8Encode.size + 2 := by
  rw [rb_obj, ByteArray.size_append, ByteArray.size_append,
    show (([0x7B] : List UInt8).toByteArray).size = 1 from rfl,
    show (([0x7D] : List UInt8).toByteArray).size = 1 from rfl]
  omega

theorem size_elems_singleton (x : Json) :
    (elemsChars [x]).utf8Encode.size = (renderBytes x).size := by
  rw [elems_singleton_utf8, renderBytes_chars]

theorem size_chars_renderBytes (j : Json) :
    (Json.chars j).utf8Encode.size = (renderBytes j).size := by
  rw [renderBytes_chars]

theorem size_elems_cons (x y : Json) (xs : List Json) :
    (elemsChars (x :: y :: xs)).utf8Encode.size =
      (renderBytes x).size + 1 + (elemsChars (y :: xs)).utf8Encode.size := by
  rw [elems_cons_utf8, ByteArray.size_append, ByteArray.size_append,
    show (([0x2C] : List UInt8).toByteArray).size = 1 from rfl, renderBytes_chars]

theorem size_members_singleton (m : KV) :
    (membersChars [m]).utf8Encode.size = (KV.chars m).utf8Encode.size := by
  rw [members_singleton_utf8]

theorem size_members_cons (m n : KV) (ms : List KV) :
    (membersChars (m :: n :: ms)).utf8Encode.size =
      (KV.chars m).utf8Encode.size + 1 + (membersChars (n :: ms)).utf8Encode.size := by
  rw [members_cons_utf8, ByteArray.size_append, ByteArray.size_append,
    show (([0x2C] : List UInt8).toByteArray).size = 1 from rfl]

theorem size_encodeString (s : JStr) :
    (encodeString s).utf8Encode.size = (renderBytes (.str s)).size := by
  rw [encodeString_utf8, rb_str]

theorem size_kv_chars (k : JStr) (v : Json) :
    (KV.chars (KV.mk k v)).utf8Encode.size =
      (renderBytes (.str k)).size + 1 + (renderBytes v).size := by
  rw [kv_chars_utf8, ByteArray.size_append, ByteArray.size_append,
    show (([0x3A] : List UInt8).toByteArray).size = 1 from rfl, size_encodeString,
    size_chars_renderBytes]

/-! ## Fuel accounting -/

/-- Fuel needed by `arrGo` for the renderings of a list of elements. -/
noncomputable def elemsFuelB (xs : List Json) : Nat := 2 * (elemsChars xs).utf8Encode.size + 8

/-- Fuel needed by `objGo` for the renderings of a list of members. -/
noncomputable def membersFuelB (kvs : List KV) : Nat := 2 * (membersChars kvs).utf8Encode.size + 8

/-- Fuel needed by `val` on the rendering of a value.  The aggregate cases use
the loop bounds, so every requirement below is arithmetic on rendering sizes. -/
noncomputable def valFuel : Json → Nat
  | .null => 2
  | .bool _ => 2
  | .num n => (renderBytes (.num n)).size + 2
  | .str s => (renderBytes (.str s)).size + 2
  | .arr xs => elemsFuelB xs
  | .obj kvs => membersFuelB kvs

theorem valFuel_null : valFuel (.null) = 2 := by rw [valFuel]
theorem valFuel_true : valFuel (.bool true) = 2 := by rw [valFuel]
theorem valFuel_false : valFuel (.bool false) = 2 := by rw [valFuel]
theorem valFuel_num (n : Num) : valFuel (.num n) = (renderBytes (.num n)).size + 2 := by
  rw [valFuel]
theorem valFuel_str (s : JStr) : valFuel (.str s) = (renderBytes (.str s)).size + 2 := by
  rw [valFuel]
theorem valFuel_arr (xs : List Json) : valFuel (.arr xs) = elemsFuelB xs := by rw [valFuel]
theorem valFuel_obj (kvs : List KV) : valFuel (.obj kvs) = membersFuelB kvs := by rw [valFuel]

theorem elemsFuelB_eq (xs : List Json) :
    elemsFuelB xs = 2 * (elemsChars xs).utf8Encode.size + 8 := by rw [elemsFuelB]
theorem membersFuelB_eq (kvs : List KV) :
    membersFuelB kvs = 2 * (membersChars kvs).utf8Encode.size + 8 := by rw [membersFuelB]

/-- `valFuel` is quadratic in the size of the rendering. -/
theorem valFuel_le (j : Json) : valFuel j ≤ 2 * (renderBytes j).size + 6 := by
  cases j with
  | null => rw [valFuel_null, size_rb_null]; omega
  | bool b =>
      cases b with
      | true => rw [valFuel_true, size_rb_true]; omega
      | false => rw [valFuel_false, size_rb_false]; omega
  | num n => rw [valFuel_num]; omega
  | str s => rw [valFuel_str]; omega
  | arr xs => rw [valFuel_arr, elemsFuelB_eq, size_rb_arr]; omega
  | obj kvs => rw [valFuel_obj, membersFuelB_eq, size_rb_obj]; omega

/-! ## Byte access helpers -/

theorem bt_after_body (pre post body : ByteArray) :
    bt (pre ++ body ++ post) (pre.size + body.size) = bt post 0 := by
  have h : (pre ++ body).size = pre.size + body.size := ByteArray.size_append
  rw [← h]
  exact bt_append_right _ _ 0

theorem bt_byte_head_of (pre post : ByteArray) (u : UInt8) :
    bt (pre ++ [u].toByteArray ++ post) pre.size = u := by
  rw [ByteArray.append_assoc, bt_prefix]
  exact bt_singleton2 u post

theorem bt_ascii_at_tail' (ds : List Char) (tail : ByteArray) (hd : IsDecDigits ds)
    (k : Nat) (hk : k < ds.length) :
    bt (ds.utf8Encode ++ tail) k = (ds[k]'hk).val.toUInt8 :=
  bt_ascii_at_tail ds tail (fun c hc => IsDecDigits.utf8Size_one hd hc) k hk

theorem bt_ascii_zero' (ds : List Char) (hd : IsDecDigits ds) (hne : ds ≠ []) :
    bt ds.utf8Encode 0 = (ds[0]'(List.length_pos_iff.mpr hne)).val.toUInt8 :=
  bt_ascii_zero ds (fun c hc => IsDecDigits.utf8Size_one hd hc) (List.length_pos_iff.mpr hne)

/-- `frac` without a decimal point, at an arbitrary index. -/
theorem frac_end_at (b : ByteArray) (i0 : Nat) (neg : Bool) (ip F : Nat)
    (hdot : bt b i0 ≠ 0x2E) (hF : 1 ≤ F) :
    frac b F i0 neg ip =
      if neg && ip == 0 then none
      else some (Num.int (if neg then -(Int.ofNat ip) else Int.ofNat ip), i0) := by
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  rw [frac.eq_2, if_neg (by intro h; exact hdot (beq_iff_eq.mp h))]

/-- The number reader on a digit run that is followed by a delimiter. -/
theorem num_digit_end_at (b : ByteArray) (i i0 : Nat) (neg : Bool)
    (ds : List Char) (d : Nat) (rest : List Char) (F : Nat)
    (hds : ds = Nat.digitChar d :: rest) (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hdig : IsDecDigits ds) (hpos : decDigitsVal ds ≠ 0)
    (hstart : (if (bt b i == 0x2D) = true then i + 1 else i) = i0)
    (hneg : (bt b i == 0x2D) = neg)
    (hb0 : bt b i0 = UInt8.ofNat (48 + d))
    (hbyte : ∀ (k : Nat) (hk : k < ds.length), bt b (i0 + k) = (ds[k]'hk).val.toUInt8)
    (hstop : isDigit (bt b (i0 + ds.length)) = false)
    (hdot : bt b (i0 + ds.length) ≠ 0x2E)
    (hle : ds.length ≤ F + 1) (hF : 1 ≤ F) :
    num b (F + 2) i = some (Num.int
      (if neg then -(Int.ofNat (decDigitsVal ds)) else Int.ofNat (decDigitsVal ds)),
      i0 + ds.length) := by
  obtain ⟨hne2D, hne30, h31⟩ := digit_byte_branch hd1 hd9
  have hposb : ((List.foldl (fun a c => a * 10 + decDigitVal c) 0 ds == 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact hpos (by rw [decDigitsVal]; exact beq_iff_eq.mp h)
  rw [show F + 2 = (F + 1) + 1 from rfl, num.eq_2]
  dsimp only
  rw [hstart, hneg, hb0]
  simp only [hne2D, hne30, h31, Bool.false_eq_true, if_true, if_false]
  have hgo := digitsGo_at b ds i0 (F + 1) 0 hdig hle hbyte hstop
  rw [hgo]
  dsimp only
  rw [frac_end_at b (i0 + ds.length) neg _ (F + 1) hdot (by omega)]
  rw [hposb]
  simp only [Bool.and_false, Bool.false_eq_true, if_false, decDigitsVal]

/-! ## The number reader on numbers embedded in a larger document -/

theorem intChars_head_digits {z : Int} (hpos : 0 < z.natAbs) :
    ∃ (d : Nat) (rest : List Char), 1 ≤ d ∧ d ≤ 9 ∧
      Nat.toDigits 10 z.natAbs = Nat.digitChar d :: rest :=
  toDigits_decomp z.natAbs hpos


/-! ## Reading bounds and test agreement for the number readers -/

theorem isDigit_false_lt {c : UInt8} (h : isDigit c = false) :
    c.toNat < 48 ∨ 57 < c.toNat := by
  have h' := (isDigit_false_iff_toNat c).1 h
  omega

theorem not_digit_beq_30 {c : UInt8} (h : isDigit c = false) : (c == 0x30) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have he : c = 0x30 := beq_iff_eq.mp hh
  rw [he] at h
  exact absurd h (by decide)

theorem not_digit_range {c : UInt8} (h : isDigit c = false) :
    (decide (0x31 ≤ c) && decide (c ≤ 0x39)) = false := by
  rcases isDigit_false_lt h with h' | h'
  · have h1 : (decide (0x31 ≤ c)) = false := by
      rw [decide_eq_false_iff_not, UInt8.le_iff_toNat_le]
      have : (0x31 : UInt8).toNat = 49 := by decide
      omega
    rw [h1]; rfl
  · have h2 : (decide (c ≤ 0x39)) = false := by
      rw [decide_eq_false_iff_not, UInt8.le_iff_toNat_le]
      have : (0x39 : UInt8).toNat = 57 := by decide
      omega
    simp [h2]

theorem digitsGo_snd_ge (b : ByteArray) (F i acc v j : Nat)
    (h : digitsGo b F i acc = (v, j)) : i ≤ j := by
  induction F generalizing i acc v j with
  | zero =>
      rw [digitsGo.eq_1] at h
      simp only [Prod.mk.injEq] at h
      omega
  | succ F ih =>
      rw [digitsGo.eq_2] at h
      by_cases hd : isDigit (bt b i) = true
      · rw [if_pos hd] at h
        exact Nat.le_trans (Nat.le_succ i) (ih (i + 1) (acc * 10 + (bt b i - 0x30).toNat) v j h)
      · rw [if_neg hd] at h
        simp only [Prod.mk.injEq] at h
        omega

theorem frac_snd_ge (b : ByteArray) (F i : Nat) (neg : Bool) (ip : Nat) (n : Num) (j : Nat)
    (h : frac b F i neg ip = some (n, j)) : i ≤ j := by
  cases F with
  | zero => rw [frac.eq_1] at h; exact absurd h (by simp)
  | succ F =>
      rw [frac.eq_2] at h
      by_cases hdot : bt b i = 0x2E
      · rw [if_pos (beq_iff_eq.mpr hdot)] at h
        by_cases hd : isDigit (bt b (i + 1)) = true
        · rw [if_pos hd] at h
          cases hgo : digitsGo b F (i + 1) 0 with
          | mk fp jj =>
              rw [hgo] at h
              dsimp only at h
              by_cases hmod : (ip * 10 ^ (jj - (i + 1)) + fp) % 10 == 0
              · rw [if_pos hmod] at h; exact absurd h (by simp)
              · rw [if_neg hmod] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                have := digitsGo_snd_ge b F (i + 1) 0 fp jj hgo
                omega
        · rw [if_neg hd] at h; exact absurd h (by simp)
      · rw [if_neg (by intro hh; exact hdot (beq_iff_eq.mp hh))] at h
        by_cases h2 : (neg && ip == 0) = true
        · rw [if_pos h2] at h; exact absurd h (by simp)
        · rw [if_neg h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          omega

theorem num_snd_ge (b : ByteArray) (F i : Nat) (n : Num) (j : Nat)
    (h : num b F i = some (n, j)) : i ≤ j := by
  cases F with
  | zero => rw [num.eq_1] at h; exact absurd h (by simp)
  | succ F =>
      rw [num.eq_2] at h
      dsimp only at h
      by_cases hdash : (bt b i == 0x2D) = true
      · rw [if_pos hdash] at h
        by_cases h30 : (bt b (i + 1) == 0x30) = true
        · rw [if_pos h30] at h
          have := frac_snd_ge b F (i + 1 + 1) (bt b i == 0x2D) 0 n j h
          omega
        · rw [if_neg h30] at h
          by_cases hr : (decide (0x31 ≤ bt b (i + 1)) && decide (bt b (i + 1) ≤ 0x39)) = true
          · rw [if_pos hr] at h
            cases hgo : digitsGo b F (i + 1) 0 with
            | mk fp jj =>
                rw [hgo] at h
                dsimp only at h
                have h1 := frac_snd_ge b F jj (bt b i == 0x2D) fp n j h
                have h2 := digitsGo_snd_ge b F (i + 1) 0 fp jj hgo
                omega
          · rw [if_neg hr] at h; exact absurd h (by simp)
      · rw [if_neg hdash] at h
        by_cases h30 : (bt b i == 0x30) = true
        · rw [if_pos h30] at h
          have := frac_snd_ge b F (i + 1) (bt b i == 0x2D) 0 n j h
          omega
        · rw [if_neg h30] at h
          by_cases hr : (decide (0x31 ≤ bt b i) && decide (bt b i ≤ 0x39)) = true
          · rw [if_pos hr] at h
            cases hgo : digitsGo b F i 0 with
            | mk fp jj =>
                rw [hgo] at h
                dsimp only at h
                have h1 := frac_snd_ge b F jj (bt b i == 0x2D) fp n j h
                have h2 := digitsGo_snd_ge b F i 0 fp jj hgo
                omega
          · rw [if_neg hr] at h; exact absurd h (by simp)
namespace LeanJson.Fast


/-! ## The number reader on an embedded number -/

theorem bt_end_ff (Y : ByteArray) : bt Y Y.size = 0xFF := by
  rw [bt_of_ge (by omega)]

/-- The byte at the end of `Y` (as seen from `Y ++ post`) is a valid stopping
point for the number readers. -/
def StopOk (Y post : ByteArray) : Prop :=
  isDigit (bt (Y ++ post) Y.size) = false ∧ bt (Y ++ post) Y.size ≠ 0x2E ∧
    bt (Y ++ post) Y.size ≠ 0x2D

theorem bt_end_isDigit (Y : ByteArray) : isDigit (bt Y Y.size) = false := by
  rw [bt_end_ff]; exact not_isDigit_ff

theorem bt_end_ne_dot (Y : ByteArray) : bt Y Y.size ≠ 0x2E := by
  rw [bt_end_ff]; decide

theorem bt_end_ne_dash (Y : ByteArray) : bt Y Y.size ≠ 0x2D := by
  rw [bt_end_ff]; decide

theorem bt_end_beq_dash (Y : ByteArray) : (bt Y Y.size == 0x2D) = false := by
  rw [bt_end_ff]; decide

theorem bt_end_beq_30 (Y : ByteArray) : (bt Y Y.size == 0x30) = false := by
  rw [bt_end_ff]; decide

theorem bt_end_range (Y : ByteArray) :
    (decide (0x31 ≤ bt Y Y.size) && decide (bt Y Y.size ≤ 0x39)) = false := by
  rw [bt_end_ff]; decide

theorem digitsGo_congr (Y post : ByteArray) (F i acc v j : Nat)
    (his : isDigit (bt (Y ++ post) Y.size) = false)
    (h1 : digitsGo Y F i acc = (v, j)) (hij : i ≤ j) (hj : j ≤ Y.size) :
    digitsGo (Y ++ post) F i acc = (v, j) := by
  induction F generalizing i acc v j with
  | zero =>
      rw [digitsGo.eq_1] at h1
      rw [digitsGo.eq_1]
      exact h1
  | succ F ih =>
      rw [digitsGo.eq_2] at h1
      rw [digitsGo.eq_2]
      rcases Nat.lt_or_ge i Y.size with hi | hi
      · have hbe : bt (Y ++ post) i = bt Y i := bt_append_left hi
        rw [hbe]
        by_cases hd : isDigit (bt Y i) = true
        · rw [if_pos hd] at h1 ⊢
          have hij' : i + 1 ≤ j := digitsGo_snd_ge Y F (i + 1) (acc * 10 + (bt Y i - 0x30).toNat) v j h1
          exact ih (i + 1) (acc * 10 + (bt Y i - 0x30).toNat) v j h1 hij' hj
        · rw [if_neg hd] at h1 ⊢
          exact h1
      · have hie : i = Y.size := by omega
        rw [hie] at h1 ⊢
        rw [bt_end_isDigit Y] at h1
        rw [his]
        simp only [Bool.false_eq_true, if_false] at h1 ⊢
        exact h1

theorem frac_congr (Y post : ByteArray) (F i : Nat) (neg : Bool) (ip : Nat)
    (n : Num) (j : Nat)
    (hs : StopOk Y post)
    (h1 : frac Y F i neg ip = some (n, j)) (hij : i ≤ j) (hj : j ≤ Y.size) :
    frac (Y ++ post) F i neg ip = some (n, j) := by
  cases F with
  | zero => rw [frac.eq_1] at h1; exact absurd h1 (by simp)
  | succ F =>
      rw [frac.eq_2] at h1
      rw [frac.eq_2]
      rcases Nat.lt_or_ge i Y.size with hi | hi
      · have hbe : bt (Y ++ post) i = bt Y i := bt_append_left hi
        rw [hbe]
        by_cases hdot : bt Y i = 0x2E
        · rw [if_pos (beq_iff_eq.mpr hdot)] at h1 ⊢
          rcases Nat.lt_or_ge (i + 1) Y.size with hi2 | hi2
          · have hbe2 : bt (Y ++ post) (i + 1) = bt Y (i + 1) := bt_append_left hi2
            rw [hbe2]
            by_cases hd : isDigit (bt Y (i + 1)) = true
            · rw [if_pos hd] at h1 ⊢
              cases hgo : digitsGo Y F (i + 1) 0 with
              | mk fp jj =>
                  rw [hgo] at h1
                  dsimp only at h1
                  by_cases hmod : (ip * 10 ^ (jj - (i + 1)) + fp) % 10 == 0
                  · rw [if_pos hmod] at h1; exact absurd h1 (by simp)
                  · rw [if_neg hmod] at h1
                    simp only [Option.some.injEq, Prod.mk.injEq] at h1
                    have hjj : jj ≤ Y.size := by rw [h1.2]; exact hj
                    have hijj : i + 1 ≤ jj := digitsGo_snd_ge Y F (i + 1) 0 fp jj hgo
                    have hgo2 := digitsGo_congr Y post F (i + 1) 0 fp jj hs.1 hgo hijj hjj
                    rw [hgo2]
                    dsimp only
                    rw [if_neg hmod]
                    simp only [Option.some.injEq, Prod.mk.injEq]
                    exact h1
            · rw [if_neg hd] at h1 ⊢
              exact h1
          · have hie : i + 1 = Y.size := by omega
            rw [hie] at h1 ⊢
            rw [bt_end_isDigit Y] at h1
            rw [hs.1]
            simp only [Bool.false_eq_true, if_false] at h1 ⊢
            exact h1
        · rw [if_neg (by intro hh; exact hdot (beq_iff_eq.mp hh))] at h1 ⊢
          exact h1
      · have hie : i = Y.size := by omega
        rw [hie] at h1 ⊢
        rw [if_neg (by intro hh; exact bt_end_ne_dot Y (beq_iff_eq.mp hh))] at h1
        rw [if_neg (by intro hh; exact hs.2.1 (beq_iff_eq.mp hh))]
        exact h1


theorem beq_false_of_ne {a b : UInt8} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.mpr (fun hh => h (beq_iff_eq.mp hh))

theorem num_congr (Y post : ByteArray) (F i : Nat) (n : Num) (j : Nat)
    (hs : StopOk Y post)
    (h1 : num Y F i = some (n, j)) (hij : i ≤ j) (hj : j ≤ Y.size) :
    num (Y ++ post) F i = some (n, j) := by
  cases F with
  | zero => rw [num.eq_1] at h1; exact absurd h1 (by simp)
  | succ F =>
      rw [num.eq_2] at h1
      rw [num.eq_2]
      dsimp only at h1 ⊢
      rcases Nat.lt_or_ge i Y.size with hi | hi
      · have hi1 : bt Y i = bt (Y ++ post) i := (bt_append_left hi).symm
        rw [hi1] at h1
        by_cases hdash : (bt (Y ++ post) i == 0x2D) = true
        · rw [if_pos hdash] at h1 ⊢
          rcases Nat.lt_or_ge (i + 1) Y.size with hi2 | hi2
          · have hi2' : bt Y (i + 1) = bt (Y ++ post) (i + 1) := (bt_append_left hi2).symm
            rw [hi2'] at h1
            by_cases h30 : (bt (Y ++ post) (i + 1) == 0x30) = true
            · rw [if_pos h30] at h1 ⊢
              exact frac_congr Y post F (i + 1 + 1) (bt (Y ++ post) i == 0x2D) 0 n j hs h1
                (frac_snd_ge Y F (i + 1 + 1) (bt (Y ++ post) i == 0x2D) 0 n j h1) hj
            · rw [if_neg h30] at h1 ⊢
              by_cases hr : (decide (0x31 ≤ bt (Y ++ post) (i + 1)) &&
                  decide (bt (Y ++ post) (i + 1) ≤ 0x39)) = true
              · rw [if_pos hr] at h1 ⊢
                cases hgo : digitsGo Y F (i + 1) 0 with
                | mk fp jj =>
                    rw [hgo] at h1
                    dsimp only at h1
                    have hjj : jj ≤ Y.size := by
                      have := frac_snd_ge Y F jj (bt (Y ++ post) i == 0x2D) fp n j h1
                      omega
                    have hijj : i + 1 ≤ jj := digitsGo_snd_ge Y F (i + 1) 0 fp jj hgo
                    have hgo2 := digitsGo_congr Y post F (i + 1) 0 fp jj hs.1 hgo hijj hjj
                    rw [hgo2]
                    dsimp only
                    exact frac_congr Y post F jj (bt (Y ++ post) i == 0x2D) fp n j hs h1
                      (frac_snd_ge Y F jj (bt (Y ++ post) i == 0x2D) fp n j h1) hj
              · rw [if_neg hr] at h1 ⊢
                exact absurd h1 (by simp)
          · have hie : i + 1 = Y.size := by omega
            rw [hie] at h1
            rw [bt_end_beq_30 Y, bt_end_range Y] at h1
            simp only [Bool.false_eq_true, if_false] at h1
            exact absurd h1 (by simp)
        · rw [if_neg hdash] at h1 ⊢
          rw [hi1] at h1
          by_cases h30 : (bt (Y ++ post) i == 0x30) = true
          · rw [if_pos h30] at h1 ⊢
            exact frac_congr Y post F (i + 1) (bt (Y ++ post) i == 0x2D) 0 n j hs h1
              (frac_snd_ge Y F (i + 1) (bt (Y ++ post) i == 0x2D) 0 n j h1) hj
          · rw [if_neg h30] at h1 ⊢
            by_cases hr : (decide (0x31 ≤ bt (Y ++ post) i) &&
                decide (bt (Y ++ post) i ≤ 0x39)) = true
            · rw [if_pos hr] at h1 ⊢
              cases hgo : digitsGo Y F i 0 with
              | mk fp jj =>
                  rw [hgo] at h1
                  dsimp only at h1
                  have hjj : jj ≤ Y.size := by
                    have := frac_snd_ge Y F jj (bt (Y ++ post) i == 0x2D) fp n j h1
                    omega
                  have hijj : i ≤ jj := digitsGo_snd_ge Y F i 0 fp jj hgo
                  have hgo2 := digitsGo_congr Y post F i 0 fp jj hs.1 hgo hijj hjj
                  rw [hgo2]
                  dsimp only
                  exact frac_congr Y post F jj (bt (Y ++ post) i == 0x2D) fp n j hs h1
                    (frac_snd_ge Y F jj (bt (Y ++ post) i == 0x2D) fp n j h1) hj
            · rw [if_neg hr] at h1 ⊢
              exact absurd h1 (by simp)
      · have hie : i = Y.size := by omega
        subst hie
        rw [bt_end_beq_dash Y] at h1
        simp only [Bool.false_eq_true, if_false] at h1
        rw [bt_end_beq_30 Y, bt_end_range Y] at h1
        simp only [Bool.false_eq_true, if_false] at h1
        exact absurd h1 (by simp)

/-- The number reader on a rendering that is followed by a delimiter. -/
theorem num_render_go_tail (pre post : ByteArray) (n : Num) (hn : n.WF) (f : Nat)
    (hs : StopOk (pre ++ n.chars.utf8Encode) post) :
    num (pre ++ n.chars.utf8Encode ++ post) (f + n.chars.length + 2) pre.size
      = some (n, pre.size + n.chars.utf8Encode.size) := by
  have h1 := num_render_go pre n hn f
  have hj : pre.size + n.chars.utf8Encode.size = (pre ++ n.chars.utf8Encode).size :=
    ByteArray.size_append.symm
  have h2 := num_congr (pre ++ n.chars.utf8Encode) post (f + n.chars.length + 2) pre.size n
    (pre.size + n.chars.utf8Encode.size) hs h1 (by omega) (by omega)
  exact h2

/-! ## The structural scanner: `val`, `arrGo` and `objGo` -/

/-- A byte that terminates a value rendering inside a canonical document. -/
def StopByte (u : UInt8) : Prop := isDigit u = false ∧ u ≠ 0x2E ∧ u ≠ 0x2D

theorem stopByte_comma : StopByte 0x2C := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
theorem stopByte_rbracket : StopByte 0x5D := by
  refine ⟨?_, ?_, ?_⟩ <;> decide
theorem stopByte_rbrace : StopByte 0x7D := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem stopOk_empty (Y : ByteArray) : StopOk Y ByteArray.empty := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ByteArray.append_empty]; exact bt_end_isDigit Y
  · rw [ByteArray.append_empty]; exact bt_end_ne_dot Y
  · rw [ByteArray.append_empty]; exact bt_end_ne_dash Y

theorem stopOk_cons (Y : ByteArray) (u : UInt8) (post : ByteArray) (h : StopByte u) :
    StopOk Y ([u].toByteArray ++ post) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : bt (Y ++ ([u].toByteArray ++ post)) Y.size = u := by
    rw [bt_prefix]
    exact bt_singleton2 u post
  refine ⟨?_, ?_, ?_⟩
  · show isDigit (bt (Y ++ ([u].toByteArray ++ post)) Y.size) = false
    rw [hb]; exact h1
  · show bt (Y ++ ([u].toByteArray ++ post)) Y.size ≠ 0x2E
    rw [hb]; exact h2
  · show bt (Y ++ ([u].toByteArray ++ post)) Y.size ≠ 0x2D
    rw [hb]; exact h3

/-- The byte at the end of `body` in `pre ++ body ++ post`. -/
theorem bt_at_end (pre post body : ByteArray) (u : UInt8)
    (h : bt post 0 = u) : bt (pre ++ body ++ post) (pre.size + body.size) = u := by
  rw [bt_after_body]; exact h

/-- `val` is complete on renderings embedded in a larger document. -/
def ValOk (j : Json) : Prop :=
  j.WF → ∀ (b pre post : ByteArray) (i fuel : Nat),
    b = pre ++ renderBytes j ++ post →
    i = pre.size →
    StopOk (pre ++ renderBytes j) post →
    valFuel j ≤ fuel →
    val b (fuel + 1) i = some (j, i + (renderBytes j).size)

/-- `arrGo` is complete on the renderings of a list of array elements. -/
def ElemsOk (xs : List Json) : Prop :=
  (∀ x ∈ xs, x.WF) → ∀ (b pre post : ByteArray) (acc : List Json) (fuel : Nat),
    b = pre ++ (elemsChars xs).utf8Encode ++ ([0x5D] : List UInt8).toByteArray ++ post →
    (xs = [] → acc = []) →
    elemsFuelB xs ≤ fuel →
    arrGo b fuel pre.size acc =
      some (acc.reverse ++ xs, pre.size + (elemsChars xs).utf8Encode.size + 1)

/-- `objGo` is complete on the renderings of a list of object members. -/
def MembersOk (kvs : List KV) : Prop :=
  (∀ m ∈ kvs, m.value.WF) → ∀ (b pre post : ByteArray) (acc : List KV) (fuel : Nat),
    b = pre ++ (membersChars kvs).utf8Encode ++ ([0x7D] : List UInt8).toByteArray ++ post →
    (kvs = [] → acc = []) →
    membersFuelB kvs ≤ fuel →
    objGo b fuel pre.size acc =
      some (acc.reverse ++ kvs, pre.size + (membersChars kvs).utf8Encode.size + 1)
