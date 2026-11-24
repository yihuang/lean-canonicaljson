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

  What remains (the missing link is item 1; items 2 and 3 are bookkeeping):

  1. `num_render_go_tail`: the number reader on a rendering that is followed by
     a delimiter byte (`,` `]` `}`) or by end of input.  Plan: with
     `M = pre.size + (renderBytes j).size`, the two arrays
     `pre ++ renderBytes (.num n)` and `pre ++ renderBytes (.num n) ++ post`
     agree below `M`, and at `M` both bytes are "stops" for the number readers
     (`isDigit = false`, not `-`, not `.`).  An induction on the fuel gives
     `digitsGo_congr` / `frac_congr` / `num_congr`, from which the tail lemma
     follows with `num_render_go`.
  2. The mutual structural induction over `Json.rec` with motives
     `ValOk`/`ElemsOk`/`MembersOk` (arbitrary prefix and suffix, fuel bound
     `valFuel`/`elemsFuelB`/`membersFuelB`), giving `val_render_go_all` and the
     peeled-off `val_render_go`; the `.str` case uses `strAt_render`, the `.num`
     case uses item 1, the `.arr`/`.obj` cases use the loop motives.
  3. `scanFast_render` from `val_render_go`: `valFuel j ≤ scanFuel size - 1` by
     `valFuel_le`, then `scanFast`'s final index check.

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

theorem mem_toDigits_bounds {n : Nat} {c : Char} (hc : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  have hd := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) hc
  have h := (Char.isDigit_iff_toNat).1 hd
  have h0 : ('0'.toNat) = 48 := by decide
  have h9 : ('9'.toNat) = 57 := by decide
  omega

theorem toDigits_head_digit (n : Nat) :
    ∃ (c : Char) (rest : List Char), Nat.toDigits 10 n = c :: rest ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil Nat.toDigits_ne_nil
  exact ⟨c, rest, hc, mem_toDigits_bounds (by rw [hc]; exact List.mem_cons_self ..)⟩

theorem decMagChars_head_digit (m k : Nat) :
    ∃ (c : Char) (rest : List Char), Num.decMagChars m k = c :: rest ∧
      48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Num.decMagChars
  rw [decDigitChars_eq (NatLit.ofNat m) k]
  simp only [NatLit.chars_ofNat m]
  by_cases hk : k < (Nat.toDigits 10 m).length
  · rw [if_pos hk]
    have hne : (Nat.toDigits 10 m).take ((Nat.toDigits 10 m).length - k) ≠ [] := by
      intro h
      have h0 : ((Nat.toDigits 10 m).take ((Nat.toDigits 10 m).length - k)).length = 0 := by
        rw [h]; rfl
      rw [List.length_take, Nat.min_eq_left (by omega)] at h0
      omega
    obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil hne
    have hmem : c ∈ Nat.toDigits 10 m :=
      List.mem_of_mem_take (by rw [hc]; exact List.mem_cons_self ..)
    exact ⟨c, rest ++ '.' :: (Nat.toDigits 10 m).drop ((Nat.toDigits 10 m).length - k),
      by rw [hc]; rfl, mem_toDigits_bounds hmem⟩
  · rw [if_neg hk]
    exact ⟨'0', _ , rfl, by decide, by decide⟩

theorem Num.chars_head (n : Num) :
    ∃ (c : Char) (rest : List Char), n.chars = c :: rest ∧
      (c = '-' ∨ 48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
  cases n with
  | int z =>
      show ∃ (c : Char) (rest : List Char), Num.intChars z = c :: rest ∧
        (c = '-' ∨ 48 ≤ c.toNat ∧ c.toNat ≤ 57)
      rw [intChars_eq]
      by_cases hneg : z < 0
      · rw [if_pos hneg]
        exact ⟨'-', Nat.toDigits 10 z.natAbs, rfl, Or.inl rfl⟩
      · rw [if_neg hneg, List.nil_append]
        obtain ⟨c, rest, hc, h1, h2⟩ := toDigits_head_digit z.natAbs
        exact ⟨c, rest, hc, Or.inr ⟨h1, h2⟩⟩
  | dec m k =>
      by_cases hneg : m < 0
      · have hs : Num.signChars (m < 0) = ['-'] := by simp [Num.signChars, hneg]
        rw [show Num.chars (.dec m k) =
          Num.signChars (m < 0) ++ Num.decMagChars m.natAbs k from rfl, hs]
        exact ⟨'-', Num.decMagChars m.natAbs k, rfl, Or.inl rfl⟩
      · have hs : Num.signChars (m < 0) = [] := by simp [Num.signChars, hneg]
        rw [show Num.chars (.dec m k) =
          Num.signChars (m < 0) ++ Num.decMagChars m.natAbs k from rfl, hs, List.nil_append]
        obtain ⟨c, rest, hc, h1, h2⟩ := decMagChars_head_digit m.natAbs k
        exact ⟨c, rest, hc, Or.inr ⟨h1, h2⟩⟩

theorem num_head_byte (pre post : ByteArray) (n : Num) :
    ((bt (pre ++ n.chars.utf8Encode ++ post) pre.size == 0x2D) ||
      isDigit (bt (pre ++ n.chars.utf8Encode ++ post) pre.size)) = true := by
  obtain ⟨c, rest, hc, hcase⟩ := Num.chars_head n
  have hall : c.utf8Size = 1 := by
    rw [Char.utf8Size_eq_one_iff]
    change c.val.toNat ≤ (127 : UInt32).toNat
    change c.toNat ≤ 127
    have := Num.chars_toNat_lt (n := n) (by rw [hc]; exact List.mem_cons_self ..)
    omega
  have hbytes : (pre ++ n.chars.utf8Encode ++ post) =
      pre ++ [c.val.toUInt8].toByteArray ++ (rest.utf8Encode ++ post) := by
    rw [hc, cons_utf8_byte c c.val.toUInt8 (by
      have := Num.chars_toNat_lt (n := n) (by rw [hc]; exact List.mem_cons_self ..); omega) rfl rest]
    simp only [ByteArray.append_assoc]
  have hbt : bt (pre ++ n.chars.utf8Encode ++ post) pre.size = c.val.toUInt8 := by
    rw [hbytes]
    exact bt_byte_head_of pre (rest.utf8Encode ++ post) c.val.toUInt8
  rw [hbt]
  rcases hcase with rfl | ⟨h1, h2⟩
  · rw [show (('-').val.toUInt8) = 0x2D from by decide, show isDigit (0x2D : UInt8) = false from by decide]
    rfl
  · have hd : isDigit (c.val.toUInt8) = true := by
      rw [isDigit_iff_toNat, toUInt8_toNat_eq_of_utf8Size_one hall]
      exact ⟨h1, h2⟩
    rw [hd]
    simp

theorem beq_false_of_isDigit {u : UInt8} (h : isDigit u = true) {t : UInt8}
    (ht : t.toNat < 48 ∨ 57 < t.toNat) : (u == t) = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have he : u = t := beq_iff_eq.mp hh
  have h' := (isDigit_iff_toNat u).1 h
  rw [he] at h'
  omega

/-! ## First bytes of renderings (needed by the array and object loops) -/

theorem bt_bytes_zero (bs : List UInt8) (post : ByteArray) (h : 0 < bs.length) :
    bt (bs.toByteArray ++ post) 0 = bs[0]'h := by
  have hh := bt_list_at ByteArray.empty post bs 0 h
  simpa using hh

theorem bt_lists_first (pre : ByteArray) (bs : List UInt8) (post : ByteArray) (h : 0 < bs.length) :
    bt (pre ++ (bs.toByteArray ++ post)) pre.size = bs[0]'h := by
  rw [bt_prefix]
  exact bt_bytes_zero bs post h

theorem quoteBytes : (['"'] : List Char).utf8Encode = ([0x22] : List UInt8).toByteArray := by decide

theorem renderBytes_head_ne_rbracket (pre post : ByteArray) (j : Json) :
    bt (pre ++ renderBytes j ++ post) pre.size ≠ 0x5D := by
  cases j with
  | null =>
      rw [show pre ++ renderBytes (.null) ++ post =
        pre ++ (([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).toByteArray ++ post) from by
          rw [rb_null, ByteArray.append_assoc]]
      rw [show bt (pre ++ (([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).toByteArray ++ post)) pre.size = 0x6E from
        bt_lists_first pre _ post (by decide)]
      decide
  | bool b =>
      cases b with
      | true =>
          rw [show pre ++ renderBytes (.bool true) ++ post =
            pre ++ (([0x74, 0x72, 0x75, 0x65] : List UInt8).toByteArray ++ post) from by
              rw [rb_true, ByteArray.append_assoc]]
          rw [show bt (pre ++ (([0x74, 0x72, 0x75, 0x65] : List UInt8).toByteArray ++ post)) pre.size = 0x74 from
            bt_lists_first pre _ post (by decide)]
          decide
      | false =>
          rw [show pre ++ renderBytes (.bool false) ++ post =
            pre ++ (([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).toByteArray ++ post) from by
              rw [rb_false, ByteArray.append_assoc]]
          rw [show bt (pre ++ (([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).toByteArray ++ post)) pre.size = 0x66 from
            bt_lists_first pre _ post (by decide)]
          decide
  | str s =>
      rw [show pre ++ renderBytes (.str s) ++ post =
        pre ++ ([0x22].toByteArray ++ ((escapeChars s.toList).utf8Encode ++ (([0x22] : List UInt8).toByteArray ++ post)))
        from by
          rw [rb_str, quoteBytes]
          simp only [ByteArray.append_assoc]]
      rw [show bt (pre ++ ([0x22].toByteArray ++ ((escapeChars s.toList).utf8Encode ++
        (([0x22] : List UInt8).toByteArray ++ post)))) pre.size = 0x22 from by
        rw [← ByteArray.append_assoc]
        exact bt_byte_head_of pre _ 0x22]
      decide
  | arr xs =>
      rw [show pre ++ renderBytes (.arr xs) ++ post =
        pre ++ ([0x5B].toByteArray ++ ((elemsChars xs).utf8Encode ++ (([0x5D] : List UInt8).toByteArray ++ post)))
        from by
          rw [rb_arr]
          simp only [ByteArray.append_assoc]]
      rw [show bt (pre ++ ([0x5B].toByteArray ++ ((elemsChars xs).utf8Encode ++
        (([0x5D] : List UInt8).toByteArray ++ post)))) pre.size = 0x5B from by
        rw [← ByteArray.append_assoc]
        exact bt_byte_head_of pre _ 0x5B]
      decide
  | obj kvs =>
      rw [show pre ++ renderBytes (.obj kvs) ++ post =
        pre ++ ([0x7B].toByteArray ++ ((membersChars kvs).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post)))
        from by
          rw [rb_obj]
          simp only [ByteArray.append_assoc]]
      rw [show bt (pre ++ ([0x7B].toByteArray ++ ((membersChars kvs).utf8Encode ++
        (([0x7D] : List UInt8).toByteArray ++ post)))) pre.size = 0x7B from by
        rw [← ByteArray.append_assoc]
        exact bt_byte_head_of pre _ 0x7B]
      decide
  | num n =>
      have h := num_head_byte pre post n
      intro hc
      rw [show (bt (pre ++ n.chars.utf8Encode ++ post) pre.size) = 0x5D from by
        rw [← renderBytes_num]; exact hc] at h
      exact absurd h (by decide)

theorem kv_chars_first_byte (pre : ByteArray) (k : JStr) (v : Json) (post : ByteArray) :
    bt (pre ++ (KV.chars (KV.mk k v)).utf8Encode ++ post) pre.size = 0x22 := by
  rw [kv_chars_utf8, encodeString_utf8, quoteBytes]
  simp only [ByteArray.append_assoc]
  rw [← ByteArray.append_assoc]
  exact bt_byte_head_of pre _ 0x22

theorem kv_chars_head_ne_rbrace (pre : ByteArray) (m : KV) (tail : ByteArray) :
    bt (pre ++ (KV.chars m).utf8Encode ++ tail) pre.size ≠ 0x7D := by
  cases m with
  | mk k v =>
      rw [show bt (pre ++ (KV.chars (KV.mk k v)).utf8Encode ++ tail) pre.size = 0x22 from
        kv_chars_first_byte pre k v tail]
      decide

/-! ## The value scanner, constructor by constructor -/

theorem val_not_first {u : UInt8} (h : u = 0x2D ∨ isDigit u = true) :
    (u == 0x6E) = false ∧ (u == 0x74) = false ∧ (u == 0x66) = false ∧
    (u == 0x22) = false ∧ (u == 0x5B) = false ∧ (u == 0x7B) = false := by
  have key : ∀ t : UInt8, t ≠ 0x2D → (t.toNat < 48 ∨ 57 < t.toNat) → (u == t) = false := by
    intro t ht htn
    rcases h with rfl | hd
    · apply Bool.eq_false_iff.mpr
      intro hh
      exact ht (beq_iff_eq.mp hh).symm
    · exact beq_false_of_isDigit hd htn
  refine ⟨key 0x6E (by decide) (by decide), key 0x74 (by decide) (by decide),
    key 0x66 (by decide) (by decide), key 0x22 (by decide) (by decide),
    key 0x5B (by decide) (by decide), key 0x7B (by decide) (by decide)⟩

theorem ValOk_null : ValOk .null := by
  intro _ b pre post i fuel hb hi hs hfuel
  have hb' : b = pre ++ (([0x6E, 0x75, 0x6C, 0x6C] : List UInt8).toByteArray ++ post) := by
    rw [hb, rb_null, ByteArray.append_assoc]
  have e0 : (bt b i == 0x6E) = true := by
    have hbt : bt b i = 0x6E := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have e1 : (bt b (i + 1) == 0x75) = true := by
    have hbt : bt b (i + 1) = 0x75 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8) 1 (by decide)
    rw [hbt]; decide
  have e2 : (bt b (i + 2) == 0x6C) = true := by
    have hbt : bt b (i + 2) = 0x6C := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8) 2 (by decide)
    rw [hbt]; decide
  have e3 : (bt b (i + 3) == 0x6C) = true := by
    have hbt : bt b (i + 3) = 0x6C := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x6E, 0x75, 0x6C, 0x6C] : List UInt8) 3 (by decide)
    rw [hbt]; decide
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  rw [e0, e1, e2, e3]
  simp only [Bool.and_true, Bool.true_and, Bool.false_eq_true, if_true, if_false]
  rw [size_rb_null]

theorem ValOk_true : ValOk (.bool true) := by
  intro _ b pre post i fuel hb hi hs hfuel
  have hb' : b = pre ++ (([0x74, 0x72, 0x75, 0x65] : List UInt8).toByteArray ++ post) := by
    rw [hb, rb_true, ByteArray.append_assoc]
  have e0 : (bt b i == 0x6E) = false := by
    have hbt : bt b i = 0x74 := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have e1 : (bt b i == 0x74) = true := by
    have hbt : bt b i = 0x74 := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have f1 : (bt b (i + 1) == 0x72) = true := by
    have hbt : bt b (i + 1) = 0x72 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x74, 0x72, 0x75, 0x65] : List UInt8) 1 (by decide)
    rw [hbt]; decide
  have f2 : (bt b (i + 2) == 0x75) = true := by
    have hbt : bt b (i + 2) = 0x75 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x74, 0x72, 0x75, 0x65] : List UInt8) 2 (by decide)
    rw [hbt]; decide
  have f3 : (bt b (i + 3) == 0x65) = true := by
    have hbt : bt b (i + 3) = 0x65 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x74, 0x72, 0x75, 0x65] : List UInt8) 3 (by decide)
    rw [hbt]; decide
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  rw [e0, e1, f1, f2, f3]
  simp only [Bool.and_true, Bool.true_and, Bool.false_eq_true, if_true, if_false]
  rw [size_rb_true]

theorem ValOk_false : ValOk (.bool false) := by
  intro _ b pre post i fuel hb hi hs hfuel
  have hb' : b = pre ++ (([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8).toByteArray ++ post) := by
    rw [hb, rb_false, ByteArray.append_assoc]
  have e0 : (bt b i == 0x6E) = false := by
    have hbt : bt b i = 0x66 := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have e1 : (bt b i == 0x74) = false := by
    have hbt : bt b i = 0x66 := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have e2 : (bt b i == 0x66) = true := by
    have hbt : bt b i = 0x66 := by
      rw [hb', hi]
      exact bt_lists_first pre _ post (by decide)
    rw [hbt]; decide
  have f1 : (bt b (i + 1) == 0x61) = true := by
    have hbt : bt b (i + 1) = 0x61 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8) 1 (by decide)
    rw [hbt]; decide
  have f2 : (bt b (i + 2) == 0x6C) = true := by
    have hbt : bt b (i + 2) = 0x6C := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8) 2 (by decide)
    rw [hbt]; decide
  have f3 : (bt b (i + 3) == 0x73) = true := by
    have hbt : bt b (i + 3) = 0x73 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8) 3 (by decide)
    rw [hbt]; decide
  have f4 : (bt b (i + 4) == 0x65) = true := by
    have hbt : bt b (i + 4) = 0x65 := by
      rw [hb', hi]
      exact bt_list_at pre post ([0x66, 0x61, 0x6C, 0x73, 0x65] : List UInt8) 4 (by decide)
    rw [hbt]; decide
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  rw [e0, e1, e2, f1, f2, f3, f4]
  simp only [Bool.and_true, Bool.true_and, Bool.false_eq_true, if_true, if_false]
  rw [size_rb_false]

theorem ValOk_num (n : Num) (hn : n.WF) : ValOk (.num n) := by
  intro _ b pre post i fuel hb hi hs hfuel
  rw [renderBytes_num] at hb
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  have hhead : (((bt b i) == 0x2D) || isDigit (bt b i)) = true := by
    have h := num_head_byte pre post n
    rw [show bt b i = bt (pre ++ n.chars.utf8Encode ++ post) pre.size from by
      rw [hb, hi]]
    exact h
  have hcases : bt b i = 0x2D ∨ isDigit (bt b i) = true := by
    cases hb2 : (bt b i == 0x2D)
    · right
      simpa [hb2] using hhead
    · left
      exact beq_iff_eq.mp hb2
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := val_not_first hcases
  have hsize : n.chars.length + 2 ≤ fuel := by
    have h := hfuel
    rw [valFuel_num, size_rb_num, Num.chars_utf8Encode_size] at h
    omega
  have hs' : StopOk (pre ++ n.chars.utf8Encode) post := by
    rw [← renderBytes_num]
    exact hs
  have hnum := num_render_go_tail pre post n hn (fuel - (n.chars.length + 2)) hs'
  have hfe : fuel - (n.chars.length + 2) + n.chars.length + 2 = fuel := by omega
  rw [hfe] at hnum
  rw [f1, f2, f3, f4, f5, f6, hhead]
  simp only [Bool.false_eq_true, if_true, if_false]
  rw [show num b fuel i = some (n, pre.size + n.chars.utf8Encode.size) from by
    rw [hb, hi]; exact hnum]
  dsimp only
  rw [hi, size_rb_num]

theorem ValOk_str (s : JStr) : ValOk (.str s) := by
  intro _ b pre post i fuel hb hi hs hfuel
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  have h22 : bt b i = 0x22 := by
    rw [hb, hi, rb_str, quoteBytes]
    simp only [ByteArray.append_assoc]
    rw [← ByteArray.append_assoc]
    exact bt_byte_head_of pre _ 0x22
  have f1 : (bt b i == 0x6E) = false := by rw [h22]; decide
  have f2 : (bt b i == 0x74) = false := by rw [h22]; decide
  have f3 : (bt b i == 0x66) = false := by rw [h22]; decide
  have h22t : (bt b i == 0x22) = true := by rw [h22]; decide
  have hsz : (escapeChars s.toList).utf8Encode.size + 3 ≤ fuel - 1 := by
    have h := hfuel
    rw [valFuel_str, size_rb_str] at h
    omega
  have hstr := strAt_render s b pre post i (fuel - 1) hb hi hsz
  have hfe : fuel = (fuel - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [f1, f2, f3, h22t]
  simp only [Bool.false_eq_true, if_true, if_false]
  rw [hfe, hstr]

/-! ## The array loop -/

theorem elemsFuelB_pos (xs : List Json) : 1 ≤ elemsFuelB xs := by
  rw [elemsFuelB_eq]; omega

theorem membersFuelB_pos (kvs : List KV) : 1 ≤ membersFuelB kvs := by
  rw [membersFuelB_eq]; omega

theorem ElemsOk_nil : ElemsOk [] := by
  intro _ b pre post acc fuel hb hacc hfuel
  have hacc0 : acc = [] := hacc rfl
  subst hacc0
  have hbody : b = pre ++ (([0x5D] : List UInt8).toByteArray ++ post) := by
    rw [hb, elems_nil_utf8]
    simp only [ByteArray.append_assoc, ByteArray.empty_append]
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by
    have := elemsFuelB_pos ([] : List Json); omega⟩
  rw [arrGo.eq_2]
  have hbt : bt b pre.size = 0x5D := by
    rw [hbody, ← ByteArray.append_assoc]
    exact bt_byte_head_of pre post 0x5D
  rw [show (([].isEmpty : Bool) && (bt b pre.size == 0x5D)) = true from by
    rw [show (bt b pre.size == 0x5D) = true from by rw [hbt]; rfl]
    rfl]
  simp only [if_true, elems_nil_utf8]
  simp

theorem ElemsOk_cons (x : Json) (xs : List Json) (ihx : ValOk x) (ihxs : ElemsOk xs) :
    ElemsOk (x :: xs) := by
  intro hwf b pre post acc fuel hb hacc hfuel
  have hxwf : x.WF := hwf x (List.mem_cons_self ..)
  have hxswf : ∀ y ∈ xs, y.WF := fun y hy => hwf y (List.mem_cons_of_mem x hy)
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by
    have := elemsFuelB_pos (x :: xs); omega⟩
  rw [arrGo.eq_2]
  cases xs with
  | nil =>
      have hb2 : b = pre ++ renderBytes x ++ (([0x5D] : List UInt8).toByteArray ++ post) := by
        rw [hb, elems_singleton_utf8, renderBytes_chars, ByteArray.append_assoc]
      have hne : bt b pre.size ≠ 0x5D := by
        rw [hb2]
        exact renderBytes_head_ne_rbracket pre _ x
      have hempty : (acc.isEmpty && (bt b pre.size == 0x5D)) = false := by
        cases acc with
        | nil =>
            rw [show (bt b pre.size == 0x5D) = false from by
              apply Bool.eq_false_iff.mpr
              intro hh; exact hne (beq_iff_eq.mp hh)]
            rfl
        | cons y ys => rfl
      rw [if_neg (by rw [hempty]; exact Bool.false_ne_true)]
      have hsfuel : valFuel x ≤ fuel' - 1 := by
        have h := hfuel
        rw [elemsFuelB_eq, elems_singleton_utf8, size_chars_renderBytes x] at h
        have := valFuel_le x
        omega
      have hsok : StopOk (pre ++ renderBytes x) (([0x5D] : List UInt8).toByteArray ++ post) :=
        stopOk_cons _ 0x5D post stopByte_rbracket
      have hval := ihx hxwf b pre (([0x5D] : List UInt8).toByteArray ++ post) pre.size
        (fuel' - 1) hb2 rfl hsok hsfuel
      have hf1 : 1 ≤ fuel' := by
        have h := hfuel
        rw [elemsFuelB_eq, elems_singleton_utf8, size_chars_renderBytes x] at h
        omega
      have hfe' : fuel' = (fuel' - 1) + 1 := (Nat.sub_add_cancel hf1).symm
      rw [hfe', hval]
      dsimp only
      have hbt : bt b (pre.size + (renderBytes x).size) = 0x5D := by
        rw [hb2, bt_after_body]
        exact bt_singleton2 0x5D post
      rw [show (bt b (pre.size + (renderBytes x).size) == 0x5D) = true from by rw [hbt]; rfl]
      simp only [if_true]
      rw [List.reverse_cons]
      congr 1
      rw [elems_singleton_utf8, renderBytes_chars]
  | cons y ys =>
      have hb2 : b = pre ++ renderBytes x ++ (([0x2C] : List UInt8).toByteArray ++
          ((elemsChars (y :: ys)).utf8Encode ++ (([0x5D] : List UInt8).toByteArray ++ post))) := by
        rw [hb, elems_cons_utf8, renderBytes_chars]
        simp only [ByteArray.append_assoc]
      have hne : bt b pre.size ≠ 0x5D := by
        rw [hb2]
        exact renderBytes_head_ne_rbracket pre _ x
      have hempty : (acc.isEmpty && (bt b pre.size == 0x5D)) = false := by
        cases acc with
        | nil =>
            rw [show (bt b pre.size == 0x5D) = false from by
              apply Bool.eq_false_iff.mpr
              intro hh; exact hne (beq_iff_eq.mp hh)]
            rfl
        | cons y' ys' => rfl
      rw [if_neg (by rw [hempty]; exact Bool.false_ne_true)]
      have hsfuel : valFuel x ≤ fuel' - 1 := by
        have h := hfuel
        rw [elemsFuelB_eq, size_elems_cons] at h
        have := valFuel_le x
        omega
      have hsok : StopOk (pre ++ renderBytes x) (([0x2C] : List UInt8).toByteArray ++
          ((elemsChars (y :: ys)).utf8Encode ++ (([0x5D] : List UInt8).toByteArray ++ post))) :=
        stopOk_cons _ 0x2C _ stopByte_comma
      have hval := ihx hxwf b pre _ pre.size (fuel' - 1) hb2 rfl hsok hsfuel
      have hf1 : 1 ≤ fuel' := by
        have h := hfuel
        rw [elemsFuelB_eq, size_elems_cons] at h
        omega
      have hfe' : fuel' = (fuel' - 1) + 1 := (Nat.sub_add_cancel hf1).symm
      rw [hfe', hval]
      dsimp only
      rw [← hfe']
      have hbt : bt b (pre.size + (renderBytes x).size) = 0x2C := by
        rw [hb2, bt_after_body]
        exact bt_singleton2 0x2C _
      have hf5 : (bt b (pre.size + (renderBytes x).size) == 0x5D) = false := by
        rw [hbt]; decide
      rw [hf5]
      simp only [Bool.false_eq_true, if_false]
      rw [show (bt b (pre.size + (renderBytes x).size) == 0x2C) = true from by rw [hbt]; rfl]
      simp only [if_true]
      have hb3 : b = ((pre ++ renderBytes x ++ ([0x2C] : List UInt8).toByteArray) ++
          (elemsChars (y :: ys)).utf8Encode ++ ([0x5D] : List UInt8).toByteArray) ++ post := by
        rw [hb2]
        simp only [ByteArray.append_assoc]
      have hf' : elemsFuelB (y :: ys) ≤ fuel' := by
        have h := hfuel
        rw [elemsFuelB_eq, size_elems_cons] at h
        rw [elemsFuelB_eq]
        omega
      have hih := ihxs hxswf b (pre ++ renderBytes x ++ ([0x2C] : List UInt8).toByteArray) post
        (x :: acc) fuel' hb3 (by intro h; exact absurd h (by simp)) hf'
      rw [show pre.size + (renderBytes x).size + 1 =
        (pre ++ renderBytes x ++ ([0x2C] : List UInt8).toByteArray).size from by
          rw [ByteArray.size_append, ByteArray.size_append]
          simp]
      rw [hih]
      have hlist : (x :: acc).reverse ++ y :: ys = acc.reverse ++ (x :: y :: ys) := by
        rw [List.reverse_cons]
        simp
      have hsz : (pre ++ renderBytes x ++ ([0x2C] : List UInt8).toByteArray).size +
          (elemsChars (y :: ys)).utf8Encode.size + 1 =
          pre.size + (elemsChars (x :: y :: ys)).utf8Encode.size + 1 := by
        rw [size_elems_cons, ByteArray.size_append, ByteArray.size_append]
        simp
        omega
      rw [hlist, hsz]

theorem kv_chars_zero (k : JStr) (v : Json) :
    bt (KV.chars (KV.mk k v)).utf8Encode 0 = 0x22 := by
  have h := kv_chars_first_byte ByteArray.empty k v ByteArray.empty
  simpa using h

theorem membersChars_zero (m : KV) (ms : List KV) (rest : ByteArray) :
    bt ((membersChars (m :: ms)).utf8Encode ++ rest) 0 = 0x22 := by
  have hpos : 0 < ((KV.chars m).utf8Encode).size := by
    cases m with
    | mk k v =>
        rw [kv_chars_utf8, ByteArray.size_append, ByteArray.size_append]
        have h1 : 0 < (encodeString k).utf8Encode.size := by
          rw [encodeString_utf8, ByteArray.size_append, ByteArray.size_append]
          have h2 : 0 < (['"'].utf8Encode).size := by rw [quoteBytes]; simp
          omega
        omega
  cases ms with
  | nil =>
      rw [members_singleton_utf8]
      rw [bt_append_left (a := (KV.chars m).utf8Encode) hpos]
      cases m with
      | mk k v => exact kv_chars_zero k v
  | cons n ns =>
      rw [members_cons_utf8]
      rw [show ((KV.chars m).utf8Encode ++ ([0x2C] : List UInt8).toByteArray ++
          (membersChars (n :: ns)).utf8Encode) ++ rest =
          (KV.chars m).utf8Encode ++ (([0x2C] : List UInt8).toByteArray ++
            ((membersChars (n :: ns)).utf8Encode ++ rest)) from by
        simp only [ByteArray.append_assoc]]
      rw [bt_append_left (a := (KV.chars m).utf8Encode) hpos]
      cases m with
      | mk k v => exact kv_chars_zero k v

theorem membersChars_head_ne_rbrace (pre : ByteArray) (m : KV) (ms : List KV) (tail : ByteArray) :
    bt (pre ++ (membersChars (m :: ms)).utf8Encode ++ tail) pre.size ≠ 0x7D := by
  rw [show pre ++ (membersChars (m :: ms)).utf8Encode ++ tail =
    pre ++ ((membersChars (m :: ms)).utf8Encode ++ tail) from by
    simp only [ByteArray.append_assoc]]
  rw [show bt (pre ++ ((membersChars (m :: ms)).utf8Encode ++ tail)) pre.size =
    bt ((membersChars (m :: ms)).utf8Encode ++ tail) 0 from bt_prefix pre _]
  rw [membersChars_zero]
  decide

theorem ValOk_arr (xs : List Json) (ih : ElemsOk xs) : ValOk (.arr xs) := by
  intro hwf b pre post i fuel hb hi hs hfuel
  rw [Json.WF.eq_5] at hwf
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  have h5B : bt b i = 0x5B := by
    rw [hb, hi, rb_arr]
    simp only [ByteArray.append_assoc]
    rw [← ByteArray.append_assoc]
    exact bt_byte_head_of pre _ 0x5B
  have f1 : (bt b i == 0x6E) = false := by rw [h5B]; decide
  have f2 : (bt b i == 0x74) = false := by rw [h5B]; decide
  have f3 : (bt b i == 0x66) = false := by rw [h5B]; decide
  have f4 : (bt b i == 0x22) = false := by rw [h5B]; decide
  have h5Bt : (bt b i == 0x5B) = true := by rw [h5B]; rfl
  have hfuel' : elemsFuelB xs ≤ fuel := by
    have h := hfuel; rw [valFuel_arr] at h; exact h
  have hbA : b = ((pre ++ ([0x5B] : List UInt8).toByteArray) ++ (elemsChars xs).utf8Encode ++
      ([0x5D] : List UInt8).toByteArray) ++ post := by
    rw [hb, rb_arr]
    simp only [ByteArray.append_assoc]
  have harr := ih hwf b (pre ++ ([0x5B] : List UInt8).toByteArray) post [] fuel hbA
    (by intro h; rfl) hfuel'
  rw [show i + 1 = (pre ++ ([0x5B] : List UInt8).toByteArray).size from by
    rw [hi, ByteArray.size_append]; simp]
  rw [f1, f2, f3, f4, h5Bt]
  simp only [Bool.false_eq_true, if_true, if_false]
  rw [harr]
  dsimp only
  rw [show (pre ++ ([0x5B] : List UInt8).toByteArray).size +
      (elemsChars xs).utf8Encode.size + 1 = i + (renderBytes (.arr xs)).size from by
    rw [hi, ByteArray.size_append, size_rb_arr]
    simp
    omega]
  simp

/-! ## The object loop -/

theorem MembersOk_nil : MembersOk [] := by
  intro _ b pre post acc fuel hb hacc hfuel
  have hacc0 : acc = [] := hacc rfl
  subst hacc0
  have hbody : b = pre ++ (([0x7D] : List UInt8).toByteArray ++ post) := by
    rw [hb, members_nil_utf8]
    simp only [ByteArray.append_assoc, ByteArray.empty_append]
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by
    have := membersFuelB_pos ([] : List KV); omega⟩
  rw [objGo.eq_2]
  have hbt : bt b pre.size = 0x7D := by
    rw [hbody, ← ByteArray.append_assoc]
    exact bt_byte_head_of pre post 0x7D
  rw [show (([].isEmpty : Bool) && (bt b pre.size == 0x7D)) = true from by
    rw [show (bt b pre.size == 0x7D) = true from by rw [hbt]; rfl]
    rfl]
  simp only [if_true, members_nil_utf8]
  simp


/-! ## Byte access inside an object member -/

theorem kv_chars_flat (k : JStr) (v : Json) :
    (KV.chars (KV.mk k v)).utf8Encode =
      renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray ++ renderBytes v := by
  rw [kv_chars_utf8,
    show (encodeString k).utf8Encode = renderBytes (.str k) from by
      rw [encodeString_utf8, rb_str],
    show (Json.chars v).utf8Encode = renderBytes v from (renderBytes_chars v).symm]

theorem strBytes_pos (s : JStr) : 0 < (renderBytes (.str s)).size := by
  rw [size_rb_str]; omega

theorem bytes_pos_of_append (A B : ByteArray) (h : 0 < (A ++ B).size) : 0 < A.size ∨ 0 < B.size := by
  rw [ByteArray.size_append] at h
  omega

/-- The byte after a first chunk `X` is the single byte `u`. -/
theorem bt_chunk2 (pre : ByteArray) (X : ByteArray) (u : UInt8) (Y : ByteArray) (hX : 0 < X.size) :
    bt (pre ++ (X ++ ([u].toByteArray ++ Y))) (pre.size + X.size) = u := by
  rw [bt_preG pre (X ++ ([u].toByteArray ++ Y)) X.size]
  rw [bt_after X ([u].toByteArray ++ Y)]
  exact bt_singleton2 u Y

/-- The byte after `X` and `Y` (with single separator bytes) is `u2`. -/
theorem bt_chunk3 (pre : ByteArray) (X : ByteArray) (u1 : UInt8) (Y : ByteArray) (u2 : UInt8)
    (Z : ByteArray) (hX : 0 < X.size) :
    bt (pre ++ (X ++ ([u1].toByteArray ++ (Y ++ ([u2].toByteArray ++ Z)))))
      (pre.size + X.size + 1 + Y.size) = u2 := by
  rw [show pre.size + X.size + 1 + Y.size = pre.size + (X.size + 1 + Y.size) from by omega]
  rw [bt_preG pre (X ++ ([u1].toByteArray ++ (Y ++ ([u2].toByteArray ++ Z)))) (X.size + 1 + Y.size)]
  rw [show X ++ ([u1].toByteArray ++ (Y ++ ([u2].toByteArray ++ Z))) =
    (X ++ [u1].toByteArray) ++ (Y ++ ([u2].toByteArray ++ Z)) from by
    simp only [ByteArray.append_assoc]]
  rw [show X.size + 1 + Y.size = (X ++ [u1].toByteArray).size + Y.size from by
    rw [ByteArray.size_append]; simp]
  rw [bt_append_right (X ++ [u1].toByteArray) (Y ++ ([u2].toByteArray ++ Z)) Y.size]
  rw [bt_after Y ([u2].toByteArray ++ Z)]
  exact bt_singleton2 u2 Z

theorem bt_congr_idx {b : ByteArray} {i j : Nat} (h : i = j) (h' : bt b i = u) : bt b j = u := by
  rw [← h]; exact h'

set_option maxHeartbeats 2000000 in
theorem MembersOk_cons (m : KV) (ms : List KV) (ihm : ValOk m.value) (ihms : MembersOk ms) :
    MembersOk (m :: ms) := by
  intro hwf b pre post acc fuel hb hacc hfuel
  obtain ⟨k, v⟩ := m
  have hvwf : v.WF := hwf _ (List.mem_cons_self ..)
  have hmswf : ∀ y ∈ ms, y.value.WF := fun y hy => hwf y (List.mem_cons_of_mem _ hy)
  have ihm' : ValOk v := ihm
  have hkpos : 0 < (renderBytes (.str k)).size := strBytes_pos k
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by
    have := membersFuelB_pos (KV.mk k v :: ms); omega⟩
  rw [objGo.eq_2]
  have hne : bt b pre.size ≠ 0x7D := by
    rw [show b = (pre ++ (membersChars (KV.mk k v :: ms)).utf8Encode) ++
      (([0x7D] : List UInt8).toByteArray ++ post) from by
      rw [hb]; simp only [ByteArray.append_assoc]]
    exact membersChars_head_ne_rbrace pre (KV.mk k v) ms
      (([0x7D] : List UInt8).toByteArray ++ post)
  have hempty : (acc.isEmpty && (bt b pre.size == 0x7D)) = false := by
    cases acc with
    | nil =>
        rw [show (bt b pre.size == 0x7D) = false from by
          apply Bool.eq_false_iff.mpr
          intro hh; exact hne (beq_iff_eq.mp hh)]
        rfl
    | cons y ys => rfl
  rw [if_neg (by rw [hempty]; exact Bool.false_ne_true)]
  cases ms with
  | nil =>
      have hfuel1 : 2 * ((renderBytes (.str k)).size + 1 + (renderBytes v).size) + 8 ≤ fuel' + 1 := by
        have h := hfuel
        rw [membersFuelB_eq, members_singleton_utf8, size_kv_chars] at h
        exact h
      have hstrfuel : (escapeChars k.toList).utf8Encode.size + 3 ≤ fuel' - 1 := by
        have h1 := size_rb_str k
        omega
      have hvfuel : valFuel v ≤ fuel' - 1 := by
        have h1 := valFuel_le v
        omega
      have hf1 : 1 ≤ fuel' := by omega
      have hfe' : fuel' = (fuel' - 1) + 1 := (Nat.sub_add_cancel hf1).symm
      have hkv : b = pre ++ (renderBytes (.str k) ++ (([0x3A] : List UInt8).toByteArray ++
          (renderBytes v ++ (([0x7D] : List UInt8).toByteArray ++ post)))) := by
        rw [hb, members_singleton_utf8, kv_chars_flat]
        simp only [ByteArray.append_assoc]
      have hkvS : b = pre ++ renderBytes (.str k) ++ (([0x3A] : List UInt8).toByteArray ++
          (renderBytes v ++ (([0x7D] : List UInt8).toByteArray ++ post))) := by
        rw [hkv]; simp only [ByteArray.append_assoc]
      have hstr := strAt_render k b pre _ pre.size (fuel' - 1) hkvS rfl hstrfuel
      rw [hfe', hstr]
      dsimp only
      have hcolon : bt b (pre.size + (renderBytes (.str k)).size) = 0x3A := by
        rw [hkv]
        exact bt_chunk2 pre (renderBytes (.str k)) 0x3A
          (renderBytes v ++ (([0x7D] : List UInt8).toByteArray ++ post)) hkpos
      rw [show (bt b (pre.size + (renderBytes (.str k)).size) == 0x3A) = true from by
        rw [hcolon]; rfl]
      simp only [if_true]
      have hbV : b = (((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
          renderBytes v) ++ (([0x7D] : List UInt8).toByteArray ++ post) := by
        rw [hkvS]; simp only [ByteArray.append_assoc]
      have hval := ihm' hvwf b (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray) _
        (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size (fuel' - 1)
        hbV rfl (stopOk_cons _ 0x7D post stopByte_rbrace) hvfuel
      rw [show pre.size + (renderBytes (.str k)).size + 1 =
        (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size from by
          rw [ByteArray.size_append, ByteArray.size_append]; simp]
      rw [hval]
      dsimp only
      have hidx : (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size = pre.size + (renderBytes (.str k)).size + 1 + (renderBytes v).size := by
        rw [ByteArray.size_append, ByteArray.size_append]; simp
      have hbrace : bt b ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size) = 0x7D := by
        rw [hidx, hkv]
        exact bt_chunk3 pre (renderBytes (.str k)) 0x3A (renderBytes v) 0x7D post hkpos
      rw [show (bt b ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
        (renderBytes v).size) == 0x7D) = true from by rw [hbrace]; rfl]
      simp only [if_true]
      rw [show ((KV.mk k v :: acc).reverse) = acc.reverse ++ [KV.mk k v] from List.reverse_cons]
      congr 1
      rw [members_singleton_utf8, size_kv_chars]
      rw [ByteArray.size_append, ByteArray.size_append]
      simp
      omega
  | cons n ns =>
      have hfuel2 : 2 * ((renderBytes (.str k)).size + 1 + (renderBytes v).size + 1 +
          (membersChars (n :: ns)).utf8Encode.size) + 8 ≤ fuel' + 1 := by
        have h := hfuel
        rw [membersFuelB_eq, size_members_cons, size_kv_chars] at h
        omega
      have hstrfuel : (escapeChars k.toList).utf8Encode.size + 3 ≤ fuel' - 1 := by
        have h1 := size_rb_str k
        omega
      have hvfuel : valFuel v ≤ fuel' - 1 := by
        have h1 := valFuel_le v
        omega
      have hfr : membersFuelB (n :: ns) ≤ fuel' := by
        rw [membersFuelB_eq]
        omega
      have hf1 : 1 ≤ fuel' := by omega
      have hfe' : fuel' = (fuel' - 1) + 1 := (Nat.sub_add_cancel hf1).symm
      have hkv : b = pre ++ (renderBytes (.str k) ++ (([0x3A] : List UInt8).toByteArray ++
          (renderBytes v ++ (([0x2C] : List UInt8).toByteArray ++
            ((membersChars (n :: ns)).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post)))))) := by
        rw [hb, members_cons_utf8, kv_chars_flat]
        simp only [ByteArray.append_assoc]
      have hkvS : b = pre ++ renderBytes (.str k) ++ (([0x3A] : List UInt8).toByteArray ++
          (renderBytes v ++ (([0x2C] : List UInt8).toByteArray ++
            ((membersChars (n :: ns)).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post))))) := by
        rw [hkv]; simp only [ByteArray.append_assoc]
      have hstr := strAt_render k b pre _ pre.size (fuel' - 1) hkvS rfl hstrfuel
      rw [hfe', hstr]
      dsimp only
      have hcolon : bt b (pre.size + (renderBytes (.str k)).size) = 0x3A := by
        rw [hkv]
        exact bt_chunk2 pre (renderBytes (.str k)) 0x3A
          (renderBytes v ++ (([0x2C] : List UInt8).toByteArray ++
            ((membersChars (n :: ns)).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post)))) hkpos
      rw [show (bt b (pre.size + (renderBytes (.str k)).size) == 0x3A) = true from by
        rw [hcolon]; rfl]
      simp only [if_true]
      have hbV : b = (((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
          renderBytes v) ++ (([0x2C] : List UInt8).toByteArray ++
            ((membersChars (n :: ns)).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post))) := by
        rw [hkvS]; simp only [ByteArray.append_assoc]
      have hval := ihm' hvwf b (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray) _
        (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size (fuel' - 1)
        hbV rfl (stopOk_cons _ 0x2C _ stopByte_comma) hvfuel
      rw [show pre.size + (renderBytes (.str k)).size + 1 =
        (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size from by
          rw [ByteArray.size_append, ByteArray.size_append]; simp]
      rw [hval]
      dsimp only
      have hidx : (pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size = pre.size + (renderBytes (.str k)).size + 1 + (renderBytes v).size := by
        rw [ByteArray.size_append, ByteArray.size_append]; simp
      have hcomma : bt b ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size) = 0x2C := by
        rw [hidx, hkv]
        exact bt_chunk3 pre (renderBytes (.str k)) 0x3A (renderBytes v) 0x2C
          ((membersChars (n :: ns)).utf8Encode ++ (([0x7D] : List UInt8).toByteArray ++ post)) hkpos
      have hf7 : (bt b ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size) == 0x7D) = false := by
        rw [hcomma]; decide
      rw [hf7]
      simp only [Bool.false_eq_true, if_false]
      rw [show (bt b ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
        (renderBytes v).size) == 0x2C) = true from by rw [hcomma]; rfl]
      simp only [if_true]
      have hbR : b = ((((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
          renderBytes v ++ ([0x2C] : List UInt8).toByteArray) ++
          (membersChars (n :: ns)).utf8Encode ++ ([0x7D] : List UInt8).toByteArray) ++ post := by
        rw [hkvS]
        simp only [ByteArray.append_assoc]
      have hrec := ihms hmswf b (((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
        renderBytes v ++ ([0x2C] : List UInt8).toByteArray) post (KV.mk k v :: acc) fuel' 
        hbR (by intro h; exact absurd h (by simp)) hfr
      rw [show ((pre ++ renderBytes (.str k) ++ ([0x3A] : List UInt8).toByteArray).size +
          (renderBytes v).size + 1) =
          ((((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
            renderBytes v ++ ([0x2C] : List UInt8).toByteArray)).size from by
        rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append]
        simp]
      rw [← hfe', hrec]
      have hlist : ((KV.mk k v :: acc).reverse) ++ n :: ns = acc.reverse ++ (KV.mk k v :: n :: ns) := by
        rw [List.reverse_cons]; simp
      have hsz2 : ((((pre ++ renderBytes (.str k)) ++ ([0x3A] : List UInt8).toByteArray) ++
            renderBytes v ++ ([0x2C] : List UInt8).toByteArray)).size +
          (membersChars (n :: ns)).utf8Encode.size + 1 =
          pre.size + (membersChars (KV.mk k v :: n :: ns)).utf8Encode.size + 1 := by
        rw [size_members_cons, size_kv_chars, ByteArray.size_append, ByteArray.size_append,
          ByteArray.size_append]
        simp
        omega
      rw [hlist, hsz2]

set_option maxHeartbeats 2000000 in
theorem ValOk_obj (kvs : List KV) (ih : MembersOk kvs) : ValOk (.obj kvs) := by
  intro hwf b pre post i fuel hb hi hs hfuel
  rw [Json.WF.eq_6] at hwf
  obtain ⟨_, hvwf⟩ := hwf
  rw [show fuel + 1 = Nat.succ fuel from rfl, val.eq_2]
  try dsimp only
  have h7B : bt b i = 0x7B := by
    rw [hb, hi, rb_obj]
    simp only [ByteArray.append_assoc]
    rw [← ByteArray.append_assoc]
    exact bt_byte_head_of pre _ 0x7B
  have f1 : (bt b i == 0x6E) = false := by rw [h7B]; decide
  have f2 : (bt b i == 0x74) = false := by rw [h7B]; decide
  have f3 : (bt b i == 0x66) = false := by rw [h7B]; decide
  have f4 : (bt b i == 0x22) = false := by rw [h7B]; decide
  have f5 : (bt b i == 0x5B) = false := by rw [h7B]; decide
  have h7Bt : (bt b i == 0x7B) = true := by rw [h7B]; rfl
  have hfuel' : membersFuelB kvs ≤ fuel := by
    have h := hfuel; rw [valFuel_obj] at h; exact h
  have hbO : b = ((pre ++ ([0x7B] : List UInt8).toByteArray) ++ (membersChars kvs).utf8Encode ++
      ([0x7D] : List UInt8).toByteArray) ++ post := by
    rw [hb, rb_obj]
    simp only [ByteArray.append_assoc]
  have hobj := ih hvwf b (pre ++ ([0x7B] : List UInt8).toByteArray) post [] fuel hbO
    (by intro h; rfl) hfuel'
  rw [show i + 1 = (pre ++ ([0x7B] : List UInt8).toByteArray).size from by
    rw [hi, ByteArray.size_append]; simp]
  rw [f1, f2, f3, f4, f5, h7Bt]
  simp only [Bool.false_eq_true, if_true, if_false]
  rw [hobj]
  dsimp only
  rw [show (pre ++ ([0x7B] : List UInt8).toByteArray).size +
      (membersChars kvs).utf8Encode.size + 1 = i + (renderBytes (.obj kvs)).size from by
    rw [hi, ByteArray.size_append, size_rb_obj]
    simp
    omega]
  simp

theorem val_render_go_all : ∀ j : Json, ValOk j :=
  Json.rec (motive_1 := ValOk) (motive_2 := fun m => ValOk m.value)
    (motive_3 := ElemsOk) (motive_4 := MembersOk)
    ValOk_null
    (fun b => by cases b with
      | true => exact ValOk_true
      | false => exact ValOk_false)
    (fun n hn => ValOk_num n (by rw [Json.WF.eq_3] at hn; exact hn) hn)
    ValOk_str
    (fun xs ih => ValOk_arr xs ih)
    (fun kvs ih => ValOk_obj kvs ih)
    (fun key value ih => ih)
    ElemsOk_nil
    (fun x xs ihx ihxs => ElemsOk_cons x xs ihx ihxs)
    MembersOk_nil
    (fun m ms ihm ihms => MembersOk_cons m ms ihm ihms)

/-- `val` reads the rendering of any well-formed value, wherever it occurs. -/
theorem val_render_go (j : Json) (hwf : j.WF) (b pre post : ByteArray) (i fuel : Nat)
    (hb : b = pre ++ renderBytes j ++ post) (hi : i = pre.size)
    (hs : StopOk (pre ++ renderBytes j) post) (hfuel : valFuel j ≤ fuel) :
    val b (fuel + 1) i = some (j, i + (renderBytes j).size) :=
  val_render_go_all j hwf b pre post i fuel hb hi hs hfuel

/-- The raw scanner is complete: it accepts the rendering of every well-formed
value. -/
theorem scanFast_render (j : Json) (hwf : j.WF) : scanFast (renderBytes j) = some j := by
  have hsz1 : 1 ≤ scanFuel (renderBytes j).size := by unfold scanFuel; omega
  have hfuel : valFuel j ≤ scanFuel (renderBytes j).size - 1 := by
    have h := valFuel_le j
    unfold scanFuel
    omega
  have h := val_render_go j hwf (renderBytes j) ByteArray.empty ByteArray.empty 0
    (scanFuel (renderBytes j).size - 1) (by simp) rfl (stopOk_empty _) hfuel
  have hfe : scanFuel (renderBytes j).size = (scanFuel (renderBytes j).size - 1) + 1 :=
    (Nat.sub_add_cancel hsz1).symm
  unfold scanFast
  rw [hfe, h]
  simp
