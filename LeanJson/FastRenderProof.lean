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

