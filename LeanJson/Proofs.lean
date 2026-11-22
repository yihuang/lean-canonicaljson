/-
  Characterisation lemmas for the canonical parser:  digits, number
  literals, exponents and strings.
-/
import LeanJson.Parser

namespace LeanJson

/-! ## Boundary predicates -/

def NotDigit (c : Char) : Prop :=
  ¬ (0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39)

def DigitStop : List Char → Prop
  | [] => True
  | c :: _ => NotDigit c

def NoDot : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '.'

def NoE : List Char → Prop
  | [] => True
  | c :: _ => c ≠ 'E'

def NoDash : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '-'

/-- Characters that may follow a complete JSON value in a document. -/
def Ctx : List Char → Prop
  | [] => True
  | c :: _ => c = ',' ∨ c = ']' ∨ c = '}'

theorem Ctx.digitStop {rest : List Char} (h : Ctx rest) : DigitStop rest := by
  cases rest with
  | nil => trivial
  | cons c cs =>
      rcases h with rfl | rfl | rfl <;> simp [DigitStop, NotDigit]

theorem Ctx.noDot {rest : List Char} (h : Ctx rest) : NoDot rest := by
  cases rest with
  | nil => trivial
  | cons c cs =>
      rcases h with rfl | rfl | rfl <;> simp [NoDot]

theorem Ctx.noE {rest : List Char} (h : Ctx rest) : NoE rest := by
  cases rest with
  | nil => trivial
  | cons c cs =>
      rcases h with rfl | rfl | rfl <;> simp [NoE]

/-! ## Digits -/

theorem Digit.ofChar_eq_none {c : Char} (hc : NotDigit c) : Digit.ofChar? c = none := by
  unfold Digit.ofChar?
  rw [dite_eq_right hc]

theorem Digit.toChar_ne_zero {d : Digit} (h : d.val.val ≠ 0) : Digit.toChar d ≠ '0' := by
  intro heq
  have hnat := Digit.toChar_toNat d
  rw [heq] at hnat
  simp at hnat
  omega

theorem Digit.toChar_digit {d : Digit} (h : d.val.val ≠ 0) :
    0x31 ≤ (Digit.toChar d).toNat ∧ (Digit.toChar d).toNat ≤ 0x39 := by
  have hnat := Digit.toChar_toNat d
  have hlt : d.val.val < 10 := d.val.isLt
  omega

theorem Digit.toChar_ne_literals (d : Digit) :
    Digit.toChar d ≠ 'n' ∧ Digit.toChar d ≠ 't' ∧ Digit.toChar d ≠ 'f' ∧
    Digit.toChar d ≠ '[' ∧ Digit.toChar d ≠ '{' ∧ Digit.toChar d ≠ '"' ∧
    Digit.toChar d ≠ '-' ∧ Digit.toChar d ≠ ']' ∧ Digit.toChar d ≠ '}' := by
  have hnat := Digit.toChar_toNat d
  have hlt := d.val.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq
     have h := congrArg Char.toNat heq
     rw [hnat] at h
     simp at h
     omega)

/-! ## Number literals -/

theorem NatLit.firstChar_ne_zero (first : Fin 9) : NatLit.firstChar first ≠ '0' := by
  intro heq
  have hnat : (NatLit.firstChar first).toNat = 0x30 + (first.val + 1) :=
    Digit.toChar_toNat ⟨first.val + 1, by omega⟩
  rw [heq] at hnat
  simp at hnat

theorem NatLit.firstChar_digit (first : Fin 9) :
    0x31 ≤ (NatLit.firstChar first).toNat ∧ (NatLit.firstChar first).toNat ≤ 0x39 := by
  have hnat : (NatLit.firstChar first).toNat = 0x30 + (first.val + 1) :=
    Digit.toChar_toNat ⟨first.val + 1, by omega⟩
  have hlt : first.val < 9 := first.isLt
  omega

theorem NatLit.firstChar_fin (first : Fin 9) :
    (⟨(NatLit.firstChar first).toNat - 0x31, by
      have := NatLit.firstChar_digit first; omega⟩ : Fin 9) = first := by
  apply Fin.ext
  have hnat : (NatLit.firstChar first).toNat = 0x30 + (first.val + 1) :=
    Digit.toChar_toNat ⟨first.val + 1, by omega⟩
  simp only
  omega

theorem parseDigits_chars (ds : List Digit) (rest : List Char) (h : DigitStop rest) :
    parseDigits (ds.map Digit.toChar ++ rest) = (ds, rest) := by
  cases rest with
  | nil =>
      induction ds with
      | nil => rw [List.map_nil, List.nil_append, parseDigits.eq_2]
      | cons d ds ih =>
          rw [List.map_cons, List.append_nil, parseDigits.eq_1, Digit.ofChar_toChar]
          rw [List.append_nil] at ih
          simp only
          rw [ih]
  | cons c cs =>
      induction ds with
      | nil => rw [List.map_nil, List.nil_append, parseDigits.eq_1, Digit.ofChar_eq_none h]
      | cons d ds ih =>
          rw [List.map_cons, List.cons_append, parseDigits.eq_1, Digit.ofChar_toChar]
          simp only
          rw [ih]

theorem parseNatLit_chars (n : NatLit) (rest : List Char) (h : DigitStop rest) :
    parseNatLit (n.chars ++ rest) = some (n, rest) := by
  cases n with
  | zero =>
      simp only [NatLit.chars, List.cons_append, List.nil_append]
      rw [parseNatLit.eq_1]
  | nonzero first ds =>
      have hc0 := NatLit.firstChar_ne_zero first
      have hc := NatLit.firstChar_digit first
      simp only [NatLit.chars, NatLit.digitChars, List.cons_append]
      rw [parseNatLit.eq_2 _ _ hc0]
      rw [dite_eq_left hc]
      simp only
      rw [parseDigits_chars ds rest h]
      rw [NatLit.firstChar_fin first]

theorem NatLit.chars_not_dash (n : NatLit) (rest : List Char) :
    ∀ cs, n.chars ++ rest = '-' :: cs → False := by
  intro cs heq
  cases n with
  | zero => simp [NatLit.chars] at heq
  | nonzero first ds =>
      simp only [NatLit.chars, NatLit.digitChars] at heq
      injection heq with hhead _
      have hnat := NatLit.firstChar_digit first
      rw [hhead] at hnat
      simp at hnat

/-- A decimal digit is none of the JSON value introducers. -/
theorem digit_ne_literals {c : Char} (h : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) :
    c ≠ 'n' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ '"' ∧
      c ≠ '-' ∧ c ≠ ']' ∧ c ≠ '}' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq
     have hc : c.toNat = _ := congrArg Char.toNat heq
     simp at hc
     omega)

theorem Digit.val_ne_zero_of_ne {d : Digit} (h : d ≠ Digit.zero) : d.val.val ≠ 0 := by
  intro h0
  apply h
  cases d with
  | mk v =>
      have hv : (⟨v⟩ : Digit) = Digit.zero := by
        apply congrArg Digit.mk
        apply Fin.ext
        simpa using h0
      exact hv

theorem NatLit.digitList_ne_nil (l : NatLit) : l.digitList ≠ [] := by
  cases l with
  | zero => simp [NatLit.digitList]
  | nonzero first rest => simp [NatLit.digitList]

theorem NatLit.digitList_head_ne_zero {l : NatLit} (hl : l ≠ .zero) :
    l.digitList.head? ≠ some Digit.zero := by
  cases l with
  | zero => exact absurd rfl hl
  | nonzero first rest =>
      simp only [NatLit.digitList, List.head?_cons]
      intro heq
      have hd : (⟨⟨first.val + 1, by omega⟩⟩ : Digit) = Digit.zero := Option.some.inj heq
      have h := congrArg Digit.toNat hd
      simp [Digit.toNat, Digit.zero] at h

/-- The literal whose digit list is a nonzero digit followed by `ds`. -/
def NatLit.ofHead (d : Digit) (ds : List Digit) : NatLit :=
  .nonzero ⟨d.val.val - 1, by have := d.val.isLt; omega⟩ ds

theorem NatLit.ofHead_digitList {d : Digit} {ds : List Digit} (hd : d.val.val ≠ 0) :
    (NatLit.ofHead d ds).digitList = d :: ds := by
  cases d with
  | mk v =>
      simp only [NatLit.ofHead, NatLit.digitList]
      have hv : v.val - 1 + 1 = v.val := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hd)
      simp [hv]

theorem parseNatLit_ofHead (d : Digit) (ds : List Digit) (tail : List Char)
    (hd : d.val.val ≠ 0) (hstop : DigitStop tail) :
    parseNatLit (Digit.toChar d :: (ds.map Digit.toChar ++ tail))
      = some (NatLit.ofHead d ds, tail) := by
  have hchars : (NatLit.ofHead d ds).chars = Digit.toChar d :: ds.map Digit.toChar := by
    rw [← NatLit.digitList_chars, NatLit.ofHead_digitList hd]
    rfl
  rw [← List.cons_append, ← hchars]
  exact parseNatLit_chars _ tail hstop

theorem parseDigits_cons (d : Digit) (ds : List Digit) (tail : List Char)
    (hstop : DigitStop tail) :
    parseDigits (Digit.toChar d :: (ds.map Digit.toChar ++ tail)) = (d :: ds, tail) := by
  rw [← show ((d :: ds).map Digit.toChar) ++ tail =
      Digit.toChar d :: (ds.map Digit.toChar ++ tail) from rfl]
  exact parseDigits_chars (d :: ds) tail hstop

theorem digitsValue_zero_cons (ds : List Digit) :
    digitsValue (Digit.zero :: ds) = digitsValue ds := by
  simp [digitsValue, Digit.toNat, Digit.zero]

theorem digitsValue_zeros : ∀ (z : Nat) (ds : List Digit),
    digitsValue (zerosDigits z ++ ds) = digitsValue ds := by
  intro z
  induction z with
  | zero => intro ds; simp [zerosDigits]
  | succ z ih =>
      intro ds
      simp only [zerosDigits, List.cons_append]
      rw [digitsValue_zero_cons, ih]

theorem zerosDigits_eq_replicate (z : Nat) :
    zerosDigits z = List.replicate z Digit.zero := by
  induction z with
  | zero => rfl
  | succ z ih => rw [zerosDigits, List.replicate_succ, ih]

theorem digitsValue_ofNat_digitList (n : Nat) :
    digitsValue (NatLit.ofNat n).digitList = n := by
  rw [NatLit.digitsValue_digitList, NatLit.ofNat_val]

theorem Num.decMagChars_cons_digit (n k : Nat) :
    ∃ c cs, Num.decMagChars n k = c :: cs ∧ 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
  unfold Num.decMagChars Num.decDigitChars
  generalize hdl : (NatLit.ofNat n).digitList = dl at *
  have hne : dl ≠ [] := by rw [← hdl]; exact NatLit.digitList_ne_nil _
  by_cases hk : k < dl.length
  · rw [ite_eq_left hk]
    cases dl with
    | nil => exact absurd rfl hne
    | cons d ds =>
        have hlen : (d :: ds).length - k = ((d :: ds).length - k - 1) + 1 := by omega
        rw [hlen, List.take_succ_cons]
        by_cases hd0 : d = Digit.zero
        · subst hd0
          exact ⟨'0', _, rfl, by decide⟩
        · have hd : d.val.val ≠ 0 := Digit.val_ne_zero_of_ne hd0
          have hdig := Digit.toChar_digit hd
          exact ⟨Digit.toChar d, _, rfl, ⟨by omega, hdig.2⟩⟩
  · rw [ite_eq_right hk]
    exact ⟨'0', _, rfl, by decide⟩

theorem parseNumSign_dec (neg : Bool) (n k : Nat) (hk : k ≠ 0)
    (h10 : n % 10 ≠ 0) (hn : n ≠ 0) (tail : List Char) (hctx : Ctx tail) :
    parseNumSign neg (Num.decMagChars n k ++ tail)
      = some (.dec (if neg then -(Int.ofNat n) else Int.ofNat n) k, tail) := by
  unfold Num.decMagChars Num.decDigitChars
  generalize hdl : (NatLit.ofNat n).digitList = dl at *
  have hval : digitsValue dl = n := by rw [← hdl, digitsValue_ofNat_digitList]
  have hdlne : dl ≠ [] := by rw [← hdl]; exact NatLit.digitList_ne_nil _
  have hhead : dl.head? ≠ some Digit.zero := by
    rw [← hdl]
    exact NatLit.digitList_head_ne_zero (NatLit.ofNat_ne_zero n hn)
  by_cases hklt : k < dl.length
  · -- split: whole digits are the prefix, fraction the last `k` digits
    rw [ite_eq_left hklt]
    generalize hA : dl.take (dl.length - k) = A at *
    generalize hB : dl.drop (dl.length - k) = B at *
    have hAne : A ≠ [] := by
      intro h
      rcases List.take_eq_nil_iff.mp (by rw [hA]; exact h) with h0 | h0
      · omega
      · exact hdlne h0
    have hAhead : A.head? ≠ some Digit.zero := by
      rw [← hA, List.head?_take, ite_eq_right (by omega)]
      exact hhead
    cases A with
    | nil => exact absurd rfl hAne
    | cons d A' =>
        have hd0 : d ≠ Digit.zero := by
          intro heq
          apply hAhead
          simp [heq]
        have hd : d.val.val ≠ 0 := Digit.val_ne_zero_of_ne hd0
        have hdl_eq : dl = (d :: A') ++ B := by
          rw [← List.take_append_drop (dl.length - k) dl, hA, hB]
        have hBlen : B.length = k := by
          rw [← hB, List.length_drop, Nat.sub_sub_self (Nat.le_of_lt hklt)]
        have hBne : B ≠ [] := by
          intro h
          rw [h] at hBlen
          have : k = 0 := by simpa using hBlen.symm
          exact hk this
        have hstop : DigitStop ('.' :: (B.map Digit.toChar ++ tail)) := by
          simp [DigitStop, NotDigit]
        simp only [List.map_cons, List.cons_append, List.append_assoc]
        unfold parseNumSign
        rw [parseNatLit_ofHead d A' ('.' :: (B.map Digit.toChar ++ tail)) hd hstop]
        cases B with
        | nil => exact absurd rfl hBne
        | cons e B' =>
            simp only [List.map_cons, List.cons_append, Digit.ofChar_toChar]
            rw [parseDigits_cons e B' tail hctx.digitStop]
            dsimp only
            have hdig : (NatLit.ofHead d A').digitList ++ (e :: B') = dl := by
              rw [NatLit.ofHead_digitList hd, ← hdl_eq]
            rw [hdig, hval]
            rw [ite_eq_right h10]
            rw [hBlen]
  · -- padding: `0.` followed by zeros and the whole digit list
    rw [ite_eq_right hklt]
    have hge : dl.length ≤ k := Nat.le_of_not_lt hklt
    generalize hB : List.replicate (k - dl.length) Digit.zero ++ dl = B at *
    have hBchars : B.map Digit.toChar = List.replicate (k - dl.length) '0' ++ dl.map Digit.toChar := by
      rw [← hB, List.map_append, List.map_replicate]
      rfl
    have hBne : B ≠ [] := by
      intro h
      have hdel : List.replicate (k - dl.length) Digit.zero ++ dl = [] := by
        rw [hB, h]
      have hdl' : dl = [] := (List.append_eq_nil_iff.mp hdel).2
      exact hdlne hdl'
    simp only [List.cons_append, List.append_assoc]
    rw [← List.append_assoc, ← hBchars]
    unfold parseNumSign
    rw [parseNatLit.eq_1]
    dsimp only
    cases B with
    | nil => exact absurd rfl hBne
    | cons e B' =>
        simp only [List.map_cons, List.cons_append, Digit.ofChar_toChar]
        rw [parseDigits_cons e B' tail hctx.digitStop]
        dsimp only
        have hBval : digitsValue (e :: B') = n := by
          rw [← hB, ← zerosDigits_eq_replicate, digitsValue_zeros, hval]
        have hcomb : digitsValue (NatLit.zero.digitList ++ (e :: B')) = n := by
          rw [show NatLit.zero.digitList = [Digit.zero] from rfl, List.singleton_append,
            digitsValue_zero_cons, hBval]
        rw [hcomb, ite_eq_right h10]
        have hBl : (e :: B').length = k := by
          rw [← hB, List.length_append, List.length_replicate]
          omega
        rw [hBl]

theorem parseNumSign_zero (tail : List Char) (hctx : Ctx tail) :
    parseNumSign false (NatLit.zero.chars ++ tail) = some (.int 0, tail) := by
  have h : NatLit.zero.chars ++ tail = '0' :: tail := rfl
  unfold parseNumSign
  rw [h, parseNatLit.eq_1]
  dsimp only
  cases tail with
  | nil => simp [mkInt, NatLit.val]
  | cons c cs =>
      have hc : c ≠ '.' := by
        intro heq
        exact hctx.noDot (by rw [heq])
      cases cs <;> simp [hc, mkInt, NatLit.val]

theorem parseNumSign_int (neg : Bool) (lit : NatLit) (hl : lit ≠ .zero)
    (tail : List Char) (hctx : Ctx tail) :
    parseNumSign neg (lit.chars ++ tail) = some (mkInt neg lit, tail) := by
  unfold parseNumSign
  rw [parseNatLit_chars lit tail hctx.digitStop]
  dsimp only
  cases lit with
  | zero => exact absurd rfl hl
  | nonzero first ds =>
      cases tail with
      | nil => simp [mkInt]
      | cons c cs =>
          have hc : c ≠ '.' := by
            intro heq
            exact hctx.noDot (by rw [heq])
          cases cs <;> simp [hc, mkInt]

theorem parseNum_chars (n : Num) (hn : n.WF) (tail : List Char) (hctx : Ctx tail) :
    parseNum (n.chars ++ tail) = some (n, tail) := by
  cases n with
  | int n =>
      by_cases hn : n < 0
      · have hlit : NatLit.ofNat n.natAbs ≠ .zero :=
          NatLit.ofNat_ne_zero _ (Int.natAbs_ne_zero.2 (by omega))
        have harg : Num.chars (.int n) ++ tail =
            '-' :: ((NatLit.ofNat n.natAbs).chars ++ tail) := by
          simp [Num.chars, Num.intChars, hn]
        rw [harg, parseNum.eq_1]
        rw [parseNumSign_int true (NatLit.ofNat n.natAbs) hlit tail hctx]
        congr 1
        have h1 : ((n.natAbs : Int)) = -n := by
          simpa using Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn)
        have h2 : -((n.natAbs : Int)) = n := by rw [h1]; simp
        simp [mkInt, NatLit.ofNat_val, h2]
      · by_cases h0 : n = 0
        · subst h0
          have harg : Num.chars (.int 0) ++ tail = '0' :: tail := by
            simp [Num.chars, Num.intChars, NatLit.ofNat, NatLit.chars]
          have hdash : ∀ cs, '0' :: (tail : List Char) = '-' :: cs → False := by
            intro cs heq
            injection heq with h1 _
            exact absurd h1 (by decide)
          rw [harg, parseNum.eq_2 _ hdash]
          exact parseNumSign_zero tail hctx
        · have hlit : NatLit.ofNat n.natAbs ≠ .zero :=
            NatLit.ofNat_ne_zero _ (Int.natAbs_ne_zero.2 h0)
          have harg : Num.chars (.int n) ++ tail = (NatLit.ofNat n.natAbs).chars ++ tail := by
            simp [Num.chars, Num.intChars, hn]
          have hdash : ∀ cs, (NatLit.ofNat n.natAbs).chars ++ tail = '-' :: cs → False :=
            NatLit.chars_not_dash _ tail
          rw [harg, parseNum.eq_2 _ hdash]
          rw [parseNumSign_int false (NatLit.ofNat n.natAbs) hlit tail hctx]
          congr 1
          have h1 : ((n.natAbs : Int)) = n := by
            simpa using Int.ofNat_natAbs_of_nonneg (Int.not_lt.1 hn)
          simp [mkInt, NatLit.ofNat_val, h1]
  | dec m k =>
      obtain ⟨hk, h10⟩ := hn
      have hn0 : m.natAbs ≠ 0 := fun h => h10 (by simp [h])
      by_cases hneg : m < 0
      · have harg : Num.chars (.dec m k) ++ tail =
            '-' :: (Num.decMagChars m.natAbs k ++ tail) := by
          simp [Num.chars, Num.signChars, hneg]
        rw [harg, parseNum.eq_1]
        rw [parseNumSign_dec true m.natAbs k hk h10 hn0 tail hctx]
        congr 1
        have h1 : ((m.natAbs : Int)) = -m := by
          simpa using Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hneg)
        have h2 : -((m.natAbs : Int)) = m := by rw [h1]; simp
        rw [ite_eq_left rfl]
        simp [h2]
      · have harg : Num.chars (.dec m k) ++ tail =
            Num.decMagChars m.natAbs k ++ tail := by
          simp [Num.chars, Num.signChars, hneg]
        obtain ⟨c, cs, hchars, hd⟩ := Num.decMagChars_cons_digit m.natAbs k
        have hdash : ∀ r, Num.decMagChars m.natAbs k ++ tail = '-' :: r → False := by
          intro r heq
          rw [hchars] at heq
          injection heq with hh _
          exact (digit_ne_literals hd).2.2.2.2.2.2.1 hh
        rw [harg, parseNum.eq_2 _ hdash]
        rw [parseNumSign_dec false m.natAbs k hk h10 hn0 tail hctx]
        congr 1
        have h1 : ((m.natAbs : Int)) = m := by
          simpa using Int.ofNat_natAbs_of_nonneg (Int.not_lt.1 hneg)
        rw [ite_eq_right (by decide)]
        simp [h1]

/-! ## String parsing -/

theorem Char.toNat_ne_of_ne {c d : Char} (h : c ≠ d) : c.toNat ≠ d.toNat :=
  fun he => h (Char.toNat_inj.mp he)

theorem parseStringChars_escapeChar (c : Char) (rest : List Char)
    (cs : List Char) (r : List Char) (h : parseStringChars rest = some (cs, r)) :
    parseStringChars (escapeChar c ++ rest) = some (c :: cs, r) := by
  unfold escapeChar
  by_cases hq : c = '"'
  · rw [ite_eq_left hq]; subst hq
    show parseStringChars ('\\' :: '"' :: rest) = some ('"' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right hq]
  by_cases hb : c = '\\'
  · rw [ite_eq_left hb]; subst hb
    show parseStringChars ('\\' :: '\\' :: rest) = some ('\\' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right hb]
  by_cases h8 : c = '\x08'
  · rw [ite_eq_left h8]; subst h8
    show parseStringChars ('\\' :: 'b' :: rest) = some ('\x08' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right h8]
  by_cases h9 : c = '\x09'
  · rw [ite_eq_left h9]; subst h9
    show parseStringChars ('\\' :: 't' :: rest) = some ('\x09' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right h9]
  by_cases ha : c = '\x0A'
  · rw [ite_eq_left ha]; subst ha
    show parseStringChars ('\\' :: 'n' :: rest) = some ('\x0A' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right ha]
  by_cases hf : c = '\x0C'
  · rw [ite_eq_left hf]; subst hf
    show parseStringChars ('\\' :: 'f' :: rest) = some ('\x0C' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right hf]
  by_cases hd : c = '\x0D'
  · rw [ite_eq_left hd]; subst hd
    show parseStringChars ('\\' :: 'r' :: rest) = some ('\x0D' :: cs, r)
    simp [parseStringChars, h]
  rw [ite_eq_right hd]
  by_cases hu : c.toNat < 0x20
  · rw [ite_eq_left hu]
    have h1 : hexVal? (hexDigit (c.toNat / 16 % 16)) = some (c.toNat / 16 % 16) :=
      hexVal_hexDigit _ (by omega)
    have h2 : hexVal? (hexDigit (c.toNat % 16)) = some (c.toNat % 16) :=
      hexVal_hexDigit _ (by omega)
    have hn : (c.toNat / 16 % 16) * 0x10 + c.toNat % 16 = c.toNat := by omega
    have n8 : c.toNat ≠ 8 := by simpa using Char.toNat_ne_of_ne h8
    have n9 : c.toNat ≠ 9 := by simpa using Char.toNat_ne_of_ne h9
    have nA : c.toNat ≠ 10 := by simpa using Char.toNat_ne_of_ne ha
    have nC : c.toNat ≠ 12 := by simpa using Char.toNat_ne_of_ne hf
    have nD : c.toNat ≠ 13 := by simpa using Char.toNat_ne_of_ne hd
    have hg : c.toNat < 0x20 ∧ c.toNat ≠ 8 ∧ c.toNat ≠ 9 ∧
        c.toNat ≠ 10 ∧ c.toNat ≠ 12 ∧ c.toNat ≠ 13 :=
      ⟨hu, n8, n9, nA, nC, nD⟩
    have h0 : hexVal? '0' = some 0 := by decide
    show parseStringChars ('\\' :: 'u' :: '0' :: '0' ::
        hexDigit (c.toNat / 16 % 16) :: hexDigit (c.toNat % 16) :: rest) =
      some (c :: cs, r)
    simp [parseStringChars, h0, h1, h2, hn, hg, h, Char.ofNat_toNat]
  · rw [ite_eq_right hu]
    show parseStringChars (c :: rest) = some (c :: cs, r)
    simp [parseStringChars, hu, hb, h]

theorem parseStringChars_escapeChars (s : List Char) (rest : List Char) :
    parseStringChars (escapeChars s ++ '"' :: rest) = some (s, rest) := by
  induction s with
  | nil => simp [escapeChars, parseStringChars]
  | cons c cs ih =>
      simp only [escapeChars]
      rw [List.append_assoc]
      rw [parseStringChars_escapeChar c (escapeChars cs ++ '"' :: rest) cs rest ih]

theorem parseString_encodeString (s : JStr) (rest : List Char) :
    parseString (encodeString s ++ rest) = some (s, rest) := by
  have harg : encodeString s ++ rest = '"' :: (escapeChars s.toList ++ '"' :: rest) := by
    simp [encodeString, List.append_assoc]
  rw [harg]
  unfold parseString
  show (match parseStringChars (escapeChars s.toList ++ '"' :: rest) with
      | some (cs, r) => some (String.ofList cs, r)
      | none => none) = some (s, rest)
  rw [parseStringChars_escapeChars s.toList rest]
  simp

/-! ## First-character facts -/

theorem NatLit.firstChar_ne_literals (first : Fin 9) :
    NatLit.firstChar first ≠ 'n' ∧ NatLit.firstChar first ≠ 't' ∧
    NatLit.firstChar first ≠ 'f' ∧ NatLit.firstChar first ≠ '[' ∧
    NatLit.firstChar first ≠ '{' ∧ NatLit.firstChar first ≠ '"' ∧
    NatLit.firstChar first ≠ '-' ∧ NatLit.firstChar first ≠ ']' ∧
    NatLit.firstChar first ≠ '}' := by
  unfold NatLit.firstChar
  exact Digit.toChar_ne_literals _

theorem encodeString_cons_ne (s : JStr) (c : Char) (hc : c ≠ '"') (tail : List Char) :
    ∀ rest, encodeString s ++ tail = c :: rest → False := by
  intro rest heq
  unfold encodeString at heq
  simp only [List.cons_append] at heq
  injection heq with hh _
  exact hc hh.symm

theorem Num.chars_cons_ne_bracket (n : Num) (tail : List Char) :
    ∀ rest, n.chars ++ tail = ']' :: rest → False := by
  intro rest heq
  cases n with
  | int n =>
      by_cases hn : n < 0
      · simp only [Num.chars, Num.intChars, hn, ite_true, List.cons_append,
          List.nil_append] at heq
        injection heq with hh _
        exact absurd hh (by decide)
      · have harg : Num.chars (.int n) ++ tail = (NatLit.ofNat n.natAbs).chars ++ tail := by
          simp [Num.chars, Num.intChars, hn]
        rw [harg] at heq
        generalize hl : NatLit.ofNat n.natAbs = lit at *
        cases lit with
        | zero =>
            simp only [NatLit.chars, List.cons_append, List.nil_append] at heq
            injection heq with hh _
            exact absurd hh (by decide)
        | nonzero first ds =>
            simp only [NatLit.chars, NatLit.digitChars, List.cons_append] at heq
            injection heq with hh _
            have hd := NatLit.firstChar_digit first
            rw [hh] at hd
            simp at hd
  | dec m k =>
      by_cases hneg : m < 0
      · have harg : Num.chars (.dec m k) ++ tail =
            '-' :: (Num.decMagChars m.natAbs k ++ tail) := by
          simp [Num.chars, Num.signChars, hneg]
        rw [harg] at heq
        injection heq with hh _
        exact absurd hh (by decide)
      · have harg : Num.chars (.dec m k) ++ tail =
            Num.decMagChars m.natAbs k ++ tail := by
          simp [Num.chars, Num.signChars, hneg]
        rw [harg] at heq
        obtain ⟨c, cs, hchars, hd⟩ := Num.decMagChars_cons_digit m.natAbs k
        rw [hchars] at heq
        injection heq with hh _
        have hle := hd.2
        rw [hh] at hle
        simp at hle

theorem Json.chars_cons_ne_bracket (j : Json) (tail : List Char) :
    ∀ rest, j.chars ++ tail = ']' :: rest → False := by
  intro rest heq
  cases j with
  | null => simp [Json.chars] at heq
  | bool b => cases b <;> simp [Json.chars] at heq
  | num n => exact Num.chars_cons_ne_bracket n tail rest (by simpa [Json.chars] using heq)
  | str s =>
      exact encodeString_cons_ne s ']' (by decide) tail rest (by simpa [Json.chars] using heq)
  | arr xs => simp [Json.chars] at heq
  | obj kvs => simp [Json.chars] at heq

theorem membersChars_cons_ne_brace (m : KV) (ms : List KV) (rest : List Char) :
    ∀ r, membersChars (m :: ms) ++ '}' :: rest = '}' :: r → False := by
  rcases m with ⟨k, v⟩
  intro r heq
  cases ms with
  | nil =>
      exact encodeString_cons_ne k '}' (by decide) (':' :: (Json.chars v ++ '}' :: rest)) r (by
        simpa [membersChars, KV.chars] using heq)
  | cons n ns =>
      exact encodeString_cons_ne k '}' (by decide) (':' :: (Json.chars v ++ ',' ::
        (membersChars (n :: ns) ++ '}' :: rest))) r (by
        simpa [membersChars, KV.chars, List.cons_append] using heq)

theorem elemsChars_cons_ne_bracket (x : Json) (xs : List Json) (rest : List Char) :
    ∀ r, elemsChars (x :: xs) ++ ']' :: rest = ']' :: r → False := by
  cases xs with
  | nil =>
      intro r heq
      rw [elemsChars.eq_2] at heq
      exact Json.chars_cons_ne_bracket x (']' :: rest) r heq
  | cons y ys =>
      intro r heq
      rw [elemsChars.eq_3] at heq
      have heq' : x.chars ++ (',' :: (elemsChars (y :: ys) ++ ']' :: rest)) = ']' :: r := by
        simpa only [List.cons_append, List.append_assoc] using heq
      exact Json.chars_cons_ne_bracket x (',' :: (elemsChars (y :: ys) ++ ']' :: rest)) r heq'

/-! ## Parsing values -/

theorem parseValue_generic (fuel : Nat) (c : Char) (tail : List Char)
    (hn : c ≠ 'n') (ht : c ≠ 't') (hf : c ≠ 'f') (hl : c ≠ '[')
    (ho : c ≠ '{') (hq : c ≠ '"') (hm : c ≠ '-')
    (hd : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) :
    parseValue (fuel + 1) (c :: tail) =
      match parseNum (c :: tail) with
      | some (n, rest) => some (Json.num n, rest)
      | none => none := by
  rw [parseValue.eq_10 fuel c tail
    (fun rest h1 h2 => absurd h1 hn) (fun rest h1 h2 => absurd h1 ht)
    (fun rest h1 h2 => absurd h1 hf) (fun h => absurd h hl) (fun h => absurd h ho)
    (fun h => absurd h hq) (fun h => absurd h hm)]
  rw [ite_eq_left hd]
  rfl

theorem parseValue_num (n : Num) (hn : n.WF) (fuel : Nat) (rest : List Char)
    (hctx : Ctx rest) :
    parseValue (fuel + 1) (n.chars ++ rest) = some (.num n, rest) := by
  cases n with
  | int n =>
      by_cases hn : n < 0
      · have harg : Num.chars (.int n) ++ rest =
            '-' :: ((NatLit.ofNat n.natAbs).chars ++ rest) := by
          simp [Num.chars, Num.intChars, hn]
        rw [harg, parseValue.eq_9, ← harg]
        rw [parseNum_chars (.int n) trivial rest hctx]
      · by_cases h0 : n = 0
        · subst h0
          have harg : Num.chars (.int 0) ++ rest = '0' :: rest := by
            simp [Num.chars, Num.intChars, NatLit.ofNat, NatLit.chars]
          rw [harg, parseValue_generic fuel '0' rest (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide), ← harg]
          rw [parseNum_chars (.int 0) trivial rest hctx]
        · have hlit : NatLit.ofNat n.natAbs ≠ .zero :=
            NatLit.ofNat_ne_zero _ (Int.natAbs_ne_zero.2 h0)
          have harg : Num.chars (.int n) ++ rest = (NatLit.ofNat n.natAbs).chars ++ rest := by
            simp [Num.chars, Num.intChars, hn]
          rw [harg]
          generalize hl : NatLit.ofNat n.natAbs = lit at *
          cases lit with
          | zero => exact absurd rfl hlit
          | nonzero first ds =>
              have hnl := NatLit.firstChar_ne_literals first
              have hd := NatLit.firstChar_digit first
              have hd0 : 0x30 ≤ (NatLit.firstChar first).toNat ∧
                  (NatLit.firstChar first).toNat ≤ 0x39 := ⟨by omega, hd.2⟩
              have hchars : (NatLit.nonzero first ds).chars ++ rest =
                  NatLit.firstChar first :: (ds.map Digit.toChar ++ rest) := rfl
              rw [hchars, parseValue_generic fuel (NatLit.firstChar first)
                (ds.map Digit.toChar ++ rest) hnl.1 hnl.2.1 hnl.2.2.1 hnl.2.2.2.1
                hnl.2.2.2.2.1 hnl.2.2.2.2.2.1 hnl.2.2.2.2.2.2.1 hd0]
              rw [← hchars, ← harg]
              rw [parseNum_chars (.int n) trivial rest hctx]
  | dec m k =>
      obtain ⟨hk, h10⟩ := hn
      have hn0 : m.natAbs ≠ 0 := fun h => h10 (by simp [h])
      by_cases hneg : m < 0
      · have harg : Num.chars (.dec m k) ++ rest =
            '-' :: (Num.decMagChars m.natAbs k ++ rest) := by
          simp [Num.chars, Num.signChars, hneg]
        rw [harg, parseValue.eq_9, ← harg]
        rw [parseNum_chars (.dec m k) ⟨hk, h10⟩ rest hctx]
      · have harg : Num.chars (.dec m k) ++ rest =
            Num.decMagChars m.natAbs k ++ rest := by
          simp [Num.chars, Num.signChars, hneg]
        obtain ⟨c, cs, hchars, hd⟩ := Num.decMagChars_cons_digit m.natAbs k
        obtain ⟨hn', ht', hf', hl', ho', hq', hm', -, -⟩ := digit_ne_literals hd
        rw [harg, hchars, List.cons_append,
          parseValue_generic fuel c (cs ++ rest) hn' ht' hf' hl' ho' hq' hm' hd]
        rw [← List.cons_append, ← hchars, ← harg]
        rw [parseNum_chars (.dec m k) ⟨hk, h10⟩ rest hctx]

theorem parseValue_str (s : JStr) (fuel : Nat) (rest : List Char) :
    parseValue (fuel + 1) (encodeString s ++ rest) = some (.str s, rest) := by
  have harg : encodeString s ++ rest = '"' :: (escapeChars s.toList ++ '"' :: rest) := by
    simp [encodeString, List.append_assoc]
  rw [harg, parseValue.eq_8]
  have h : parseString ('"' :: (escapeChars s.toList ++ '"' :: rest)) = some (s, rest) := by
    have := parseString_encodeString s rest
    simpa [encodeString, List.append_assoc] using this
  rw [h]

theorem parseValue_null (fuel : Nat) (rest : List Char) :
    parseValue (fuel + 1) (Json.chars .null ++ rest) = some (.null, rest) := by
  simp [Json.chars, parseValue]

theorem parseValue_true (fuel : Nat) (rest : List Char) :
    parseValue (fuel + 1) (Json.chars (.bool true) ++ rest) = some (.bool true, rest) := by
  simp [Json.chars, parseValue]

theorem parseValue_false (fuel : Nat) (rest : List Char) :
    parseValue (fuel + 1) (Json.chars (.bool false) ++ rest) = some (.bool false, rest) := by
  simp [Json.chars, parseValue]

end LeanJson
