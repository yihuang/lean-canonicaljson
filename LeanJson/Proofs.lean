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

theorem NatLit.chars_not_dot (n : NatLit) (rest : List Char) :
    ∀ cs, n.chars ++ rest = '.' :: cs → False := by
  intro cs heq
  cases n with
  | zero => simp [NatLit.chars] at heq
  | nonzero first ds =>
      simp only [NatLit.chars, NatLit.digitChars] at heq
      injection heq with hhead _
      have hnat := NatLit.firstChar_digit first
      rw [hhead] at hnat
      simp at hnat

/-! ## Number parsing -/

theorem expChars_digitStop (expNeg : Bool) (expMag : NatLit) (rest : List Char) :
    DigitStop (Num.expChars expNeg expMag ++ rest) := by
  cases expNeg <;> simp [Num.expChars, Num.signChars, DigitStop, NotDigit]

theorem parseExpPart_pos (expMag : NatLit) (hm : expMag ≠ .zero) (tail : List Char)
    (hctx : Ctx tail) :
    parseExpPart (Num.expChars true expMag ++ tail) = some (true, expMag, tail) := by
  cases expMag with
  | zero => exact absurd rfl hm
  | nonzero first rest =>
      have hctx' : DigitStop tail := hctx.digitStop
      simp only [Num.expChars, Num.signChars, ite_true, List.nil_append,
        List.cons_append]
      rw [parseExpPart.eq_1]
      rw [parseNatLit_chars (.nonzero first rest) tail hctx']

theorem parseExpPart_neg (expMag : NatLit) (tail : List Char) (hctx : Ctx tail) :
    parseExpPart (Num.expChars false expMag ++ tail) = some (false, expMag, tail) := by
  have hctx' : DigitStop tail := hctx.digitStop
  have hdash : ∀ cs, expMag.chars ++ tail = '-' :: cs → False :=
    NatLit.chars_not_dash expMag tail
  simp only [Num.expChars, Num.signChars, Bool.false_eq_true, ite_false, List.nil_append,
    List.cons_append]
  rw [parseExpPart.eq_2 _ hdash]
  rw [parseNatLit_chars expMag tail hctx']

theorem parseNumSign_zero (tail : List Char) :
    parseNumSign false (NatLit.zero.chars ++ tail) = some (.int 0, tail) := by
  have h : NatLit.zero.chars ++ tail = '0' :: tail := rfl
  unfold parseNumSign
  rw [h, parseNatLit.eq_1]
  simp [mkInt, NatLit.val]

theorem parseNumSign_int (neg : Bool) (lit : NatLit) (hl : lit ≠ .zero)
    (tail : List Char) (hctx : Ctx tail) :
    parseNumSign neg (lit.chars ++ tail) = some (mkInt neg lit, tail) := by
  unfold parseNumSign
  rw [parseNatLit_chars lit tail hctx.digitStop]
  cases lit with
  | zero => exact absurd rfl hl
  | nonzero first ds =>
      cases ds with
      | nil =>
          cases tail with
          | nil => rfl
          | cons c cs =>
              have hc : c ≠ '.' := by
                intro heq
                apply hctx.noDot
                show c = '.'
                exact heq
              cases cs <;> simp [hc]
      | cons d ds =>
          cases tail with
          | nil => rfl
          | cons c cs =>
              have hc : c ≠ '.' := by
                intro heq
                apply hctx.noDot
                show c = '.'
                exact heq
              cases cs <;> simp [hc]

theorem parseDec_chars (neg : Bool) (first : Fin 9) (rest : List Digit) (expNeg : Bool)
    (expMag : NatLit) (h : (Num.dec neg first rest expNeg expMag).WF)
    (tail : List Char) (hctx : Ctx tail) :
    parseDec neg first (Num.fracChars rest ++ Num.expChars expNeg expMag ++ tail)
      = some (.dec neg first rest expNeg expMag, tail) := by
  obtain ⟨hne, htrail, hzero, hpos, hneg⟩ := h
  cases rest with
  | nil => exact absurd rfl hne
  | cons d ds =>
      have hok : decOK (d :: ds) expNeg expMag := ⟨hne, htrail, hzero, hpos, hneg⟩
      simp only [Num.fracChars, List.map_cons, List.cons_append, List.append_assoc]
      unfold parseDec
      dsimp only
      rw [Digit.ofChar_toChar]
      dsimp only
      rw [parseDigits_chars ds (Num.expChars expNeg expMag ++ tail)
        (expChars_digitStop expNeg expMag tail)]
      dsimp only
      cases expNeg with
      | true =>
          rw [parseExpPart_pos expMag (fun heq => hneg rfl heq) tail hctx]
          dsimp only
          rw [show mkDec neg first (d :: ds) true expMag =
              some (.dec neg first (d :: ds) true expMag) from by
            unfold mkDec
            rw [ite_eq_left hok]]
      | false =>
          rw [parseExpPart_neg expMag tail hctx]
          dsimp only
          rw [show mkDec neg first (d :: ds) false expMag =
              some (.dec neg first (d :: ds) false expMag) from by
            unfold mkDec
            rw [ite_eq_left hok]]

theorem parseNumSign_dec (neg : Bool) (first : Fin 9) (rest : List Digit) (expNeg : Bool)
    (expMag : NatLit) (h : (Num.dec neg first rest expNeg expMag).WF)
    (tail : List Char) (hctx : Ctx tail) :
    parseNumSign neg (Num.sigChars first rest ++ Num.expChars expNeg expMag ++ tail)
      = some (.dec neg first rest expNeg expMag, tail) := by
  obtain ⟨hne, htrail, hzero, hpos, hneg⟩ := h
  have hw : (Num.dec neg first rest expNeg expMag).WF := ⟨hne, htrail, hzero, hpos, hneg⟩
  cases rest with
  | nil => exact absurd rfl hne
  | cons d ds =>
      have hstop : DigitStop ('.' :: (Num.fracChars (d :: ds) ++
          Num.expChars expNeg expMag ++ tail)) := by
        simp [DigitStop, NotDigit]
      have hch : Num.sigChars first (d :: ds) ++ Num.expChars expNeg expMag ++ tail =
          (NatLit.nonzero first []).chars ++
            ('.' :: (Num.fracChars (d :: ds) ++ Num.expChars expNeg expMag ++ tail)) := rfl
      unfold parseNumSign
      rw [hch, parseNatLit_chars (.nonzero first []) _ hstop]
      dsimp only
      exact parseDec_chars neg first (d :: ds) expNeg expMag hw tail hctx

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
          exact parseNumSign_zero tail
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
  | dec neg first rest expNeg expMag =>
      cases neg with
      | true =>
          simp only [Num.chars, Num.signChars, ite_true, List.cons_append, List.nil_append,
            List.append_assoc]
          rw [parseNum.eq_1]
          simpa only [List.append_assoc] using
            parseNumSign_dec true first rest expNeg expMag hn tail hctx
      | false =>
          have hdash : ∀ cs, Num.sigChars first rest ++ Num.expChars expNeg expMag ++ tail
              = '-' :: cs → False := by
            intro cs heq
            have hnat := NatLit.firstChar_digit first
            simp only [Num.sigChars, Num.fracChars, List.cons_append, List.append_assoc] at heq
            injection heq with hhead _
            rw [hhead] at hnat
            simp at hnat
          simp only [Num.chars, Num.signChars, Bool.false_eq_true, ite_false, List.nil_append]
          rw [parseNum.eq_2 _ hdash]
          simpa only [List.append_assoc] using
            parseNumSign_dec false first rest expNeg expMag hn tail hctx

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
  | dec neg first rest' en em =>
      cases neg with
      | true =>
          simp only [Num.chars, Num.signChars, ite_true, List.cons_append, List.nil_append] at heq
          injection heq with hh _
          exact absurd hh (by decide)
      | false =>
          simp only [Num.chars, Num.signChars, Bool.false_eq_true, ite_false,
            Num.sigChars] at heq
          injection heq with hh _
          have hd := NatLit.firstChar_digit first
          rw [hh] at hd
          simp at hd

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
  | dec neg first restd en em =>
      cases neg with
      | true =>
          have harg : Num.chars (.dec true first restd en em) ++ rest =
              '-' :: (Num.sigChars first restd ++ Num.expChars en em ++ rest) := rfl
          rw [harg, parseValue.eq_9, ← harg]
          rw [parseNum_chars (.dec true first restd en em) hn rest hctx]
      | false =>
          have hnl := NatLit.firstChar_ne_literals first
          have hd := NatLit.firstChar_digit first
          have harg : Num.chars (.dec false first restd en em) ++ rest =
              NatLit.firstChar first ::
                ('.' :: (Num.fracChars restd ++ Num.expChars en em ++ rest)) := rfl
          have hd0 : 0x30 ≤ (NatLit.firstChar first).toNat ∧ (NatLit.firstChar first).toNat ≤ 0x39 :=
            ⟨by omega, hd.2⟩
          rw [harg, parseValue_generic fuel (NatLit.firstChar first)
            ('.' :: (Num.fracChars restd ++ Num.expChars en em ++ rest))
            hnl.1 hnl.2.1 hnl.2.2.1 hnl.2.2.2.1
            hnl.2.2.2.2.1 hnl.2.2.2.2.2.1 hnl.2.2.2.2.2.2.1 hd0, ← harg]
          rw [parseNum_chars (.dec false first restd en em) hn rest hctx]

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
