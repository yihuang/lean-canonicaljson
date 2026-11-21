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
  | c :: _ => c ≠ 'e'

def NumStop : List Char → Prop
  | [] => True
  | c :: _ => NotDigit c ∧ c ≠ '.' ∧ c ≠ 'e'

def NoDash : List Char → Prop
  | [] => True
  | c :: _ => c ≠ '-'

/-- Characters that may follow a complete JSON value in a document. -/
def Ctx : List Char → Prop
  | [] => True
  | c :: _ => c = ',' ∨ c = ']' ∨ c = '}'

theorem Ctx.numStop {rest : List Char} (h : Ctx rest) : NumStop rest := by
  cases rest with
  | nil => trivial
  | cons c cs =>
      rcases h with rfl | rfl | rfl <;> simp [NumStop, NotDigit]

theorem NumStop.digitStop {rest : List Char} (h : NumStop rest) : DigitStop rest := by
  cases rest with
  | nil => trivial
  | cons c cs => exact h.1

theorem NumStop.noDot {rest : List Char} (h : NumStop rest) : NoDot rest := by
  cases rest with
  | nil => trivial
  | cons c cs => exact h.2.1

theorem NumStop.noE {rest : List Char} (h : NumStop rest) : NoE rest := by
  cases rest with
  | nil => trivial
  | cons c cs => exact h.2.2

/-! ## Digits -/

theorem Digit.ofChar_eq_none {c : Char} (hc : NotDigit c) : Digit.ofChar? c = none := by
  unfold Digit.ofChar?
  rw [dite_eq_right hc]

theorem Digit.toChar_toNat (d : Digit) : (Digit.toChar d).toNat = 0x30 + d.val.val := by
  unfold Digit.toChar
  rw [Char.toNat_ofNat_of_lt]
  omega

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

/-! ## Number parsing -/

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
      simp only [NatLit.chars, List.cons_append]
      rw [parseNatLit.eq_1]
      rw [List.nil_append]
  | nonzero first ds =>
      have hfv : first.val < 9 := first.isLt
      have hne : (⟨⟨first.val + 1, by omega⟩⟩ : Digit).val.val ≠ 0 := by
        have h : (⟨⟨first.val + 1, by omega⟩⟩ : Digit).val.val = first.val + 1 := rfl
        omega
      have hc0 : (Digit.toChar ⟨first.val + 1, by omega⟩) ≠ '0' :=
        Digit.toChar_ne_zero hne
      have hc : 0x31 ≤ (Digit.toChar ⟨first.val + 1, by omega⟩).toNat ∧
          (Digit.toChar ⟨first.val + 1, by omega⟩).toNat ≤ 0x39 :=
        Digit.toChar_digit hne
      simp only [NatLit.chars, List.cons_append]
      rw [parseNatLit.eq_2 _ _ hc0]
      rw [dite_eq_left hc]
      simp only
      rw [parseDigits_chars ds rest h]
      have hnat := Digit.toChar_toNat ⟨first.val + 1, by omega⟩
      have h1 : (⟨⟨first.val + 1, by omega⟩⟩ : Digit).val.val = first.val + 1 := rfl
      rw [h1] at hnat
      have hfin : (⟨(Digit.toChar ⟨first.val + 1, by omega⟩).toNat - 0x31, by omega⟩ : Fin 9) = first := by
        apply Fin.ext
        simp only
        omega
      rw [hfin]

/-! ## Fractions and exponents -/

theorem parseFrac_none {rest : List Char} (h : NoDot rest) : parseFrac rest = (none, rest) := by
  cases rest with
  | nil => rfl
  | cons c cs =>
      rw [parseFrac.eq_2 (c :: cs) (fun c' cs' heq => by
        injection heq with h1 _
        exact h h1)]

theorem parseFrac_some (f : Frac) (rest : List Char) (h : DigitStop rest) :
    parseFrac (f.chars ++ rest) = (some f, rest) := by
  cases f with
  | mk first ds =>
      simp only [Frac.chars, List.cons_append]
      rw [parseFrac.eq_1, Digit.ofChar_toChar]
      simp only
      rw [parseDigits_chars ds rest h]

theorem parseExp_none {rest : List Char} (h : NoE rest) : parseExp rest = (none, rest) := by
  cases rest with
  | nil => rfl
  | cons c cs =>
      rw [parseExp.eq_3 (c :: cs)
        (fun cs' heq => by injection heq with h2 _; exact h h2)
        (fun cs' heq => by injection heq with h3; exact h h3)]

theorem NatLit.chars_not_dash (n : NatLit) (rest : List Char) :
    ∀ cs, n.chars ++ rest = '-' :: cs → False := by
  intro cs heq
  cases n with
  | zero => simp [NatLit.chars] at heq
  | nonzero first ds =>
      simp only [NatLit.chars] at heq
      injection heq with hhead _
      have hnat := Digit.toChar_toNat ⟨first.val + 1, by omega⟩
      have hlt : first.val < 9 := first.isLt
      rw [hhead] at hnat
      simp at hnat
      omega

theorem parseExp_some (neg : Bool) (e : NatLit) (rest : List Char) (h : DigitStop rest) :
    parseExp (expChars (some (neg, e)) ++ rest) = (some (neg, e), rest) := by
  cases neg with
  | true =>
      simp only [expChars, ite_true, List.cons_append, List.nil_append]
      rw [parseExp.eq_1]
      rw [parseNatLit_chars e rest h]
  | false =>
      have hdash : ∀ cs, e.chars ++ rest = '-' :: cs → False :=
        NatLit.chars_not_dash e rest
      simp only [expChars, Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
      rw [parseExp.eq_2 _ hdash]
      rw [parseNatLit_chars e rest h]

/-! ## Number suffix helpers -/

theorem fracChars_digitStop (f : Option Frac) (rest : List Char) (h : DigitStop rest) :
    DigitStop (fracChars f ++ rest) := by
  cases f with
  | none => simpa [fracChars] using h
  | some f =>
      cases f with
      | mk first ds =>
          simp [fracChars, Frac.chars, DigitStop, NotDigit]

theorem expChars_digitStop (e : Option (Bool × NatLit)) (rest : List Char) (h : DigitStop rest) :
    DigitStop (expChars e ++ rest) := by
  cases e with
  | none => simpa [expChars] using h
  | some p =>
      rcases p with ⟨neg, n⟩
      cases neg <;> simp [expChars, DigitStop, NotDigit]

theorem expChars_noDot (e : Option (Bool × NatLit)) (rest : List Char) (h : NoDot rest) :
    NoDot (expChars e ++ rest) := by
  cases e with
  | none => simpa [expChars] using h
  | some p =>
      rcases p with ⟨neg, n⟩
      cases neg <;> simp [expChars, NoDot]

theorem fracExp_digitStop (f : Option Frac) (e : Option (Bool × NatLit))
    (rest : List Char) (h : DigitStop rest) :
    DigitStop (fracChars f ++ (expChars e ++ rest)) := by
  cases f with
  | none => simpa [fracChars] using expChars_digitStop e rest h
  | some f =>
      cases f with
      | mk first ds =>
          simp [fracChars, Frac.chars, DigitStop, NotDigit]

theorem parseNum_aux (neg : Bool) (intPart : NatLit) (frac : Option Frac)
    (exp : Option (Bool × NatLit)) (rest : List Char) (h : NumStop rest) :
    parseNum ((if neg then (['-'] : List Char) else []) ++
        (intPart.chars ++ (fracChars frac ++ (expChars exp ++ rest))))
      = some (⟨neg, intPart, frac, exp⟩, rest) := by
  cases neg with
  | true =>
      simp only [ite_true, List.cons_append, List.nil_append]
      rw [parseNum.eq_1]
      have hd : DigitStop (fracChars frac ++ (expChars exp ++ rest)) :=
        fracExp_digitStop frac exp rest h.digitStop
      rw [parseNatLit_chars intPart (fracChars frac ++ (expChars exp ++ rest)) hd]
      cases frac with
      | none =>
          simp only [fracChars, List.nil_append]
          have hnd : NoDot (expChars exp ++ rest) := expChars_noDot exp rest h.noDot
          rw [parseFrac_none hnd]
          cases exp with
          | none =>
              simp only [expChars, List.nil_append]
              rw [parseExp_none h.noE]
          | some p =>
              rcases p with ⟨eneg, en⟩
              rw [parseExp_some eneg en rest h.digitStop]
      | some f =>
          have hds : DigitStop (expChars exp ++ rest) :=
            expChars_digitStop exp rest h.digitStop
          simp only [fracChars]
          rw [parseFrac_some f (expChars exp ++ rest) hds]
          cases exp with
          | none =>
              simp only [expChars, List.nil_append]
              rw [parseExp_none h.noE]
          | some p =>
              rcases p with ⟨eneg, en⟩
              rw [parseExp_some eneg en rest h.digitStop]
  | false =>
      simp only [Bool.false_eq_true, ite_false, List.nil_append]
      have hdash : ∀ cs, intPart.chars ++ (fracChars frac ++ (expChars exp ++ rest)) = '-' :: cs → False := by
        intro cs heq
        exact NatLit.chars_not_dash intPart (fracChars frac ++ (expChars exp ++ rest)) cs heq
      rw [parseNum.eq_2 _ hdash]
      have hd : DigitStop (fracChars frac ++ (expChars exp ++ rest)) :=
        fracExp_digitStop frac exp rest h.digitStop
      rw [parseNatLit_chars intPart (fracChars frac ++ (expChars exp ++ rest)) hd]
      cases frac with
      | none =>
          simp only [fracChars, List.nil_append]
          have hnd : NoDot (expChars exp ++ rest) := expChars_noDot exp rest h.noDot
          rw [parseFrac_none hnd]
          cases exp with
          | none =>
              simp only [expChars, List.nil_append]
              rw [parseExp_none h.noE]
          | some p =>
              rcases p with ⟨eneg, en⟩
              rw [parseExp_some eneg en rest h.digitStop]
      | some f =>
          have hds : DigitStop (expChars exp ++ rest) :=
            expChars_digitStop exp rest h.digitStop
          simp only [fracChars]
          rw [parseFrac_some f (expChars exp ++ rest) hds]
          cases exp with
          | none =>
              simp only [expChars, List.nil_append]
              rw [parseExp_none h.noE]
          | some p =>
              rcases p with ⟨eneg, en⟩
              rw [parseExp_some eneg en rest h.digitStop]

/-! ## Whole numbers -/

theorem parseNum_chars (n : Num) (rest : List Char) (h : NumStop rest) :
    parseNum (n.chars ++ rest) = some (n, rest) := by
  cases n with
  | mk neg intPart frac exp =>
      simp only [Num.chars, fracChars, expChars, List.append_assoc]
      exact parseNum_aux neg intPart frac exp rest h


/-! ## Parsing numbers as values -/

theorem Digit.toChar_ne_literals (d : Digit) :
    Digit.toChar d ≠ 'n' ∧ Digit.toChar d ≠ 't' ∧ Digit.toChar d ≠ 'f' ∧
    Digit.toChar d ≠ '[' ∧ Digit.toChar d ≠ '{' ∧ Digit.toChar d ≠ '"' ∧
    Digit.toChar d ≠ '-' := by
  have hnat := Digit.toChar_toNat d
  have hlt := d.val.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro heq
     have h := congrArg Char.toNat heq
     rw [hnat] at h
     simp at h
     omega)

theorem parseValue_generic (fuel : Nat) (c : Char) (tail : List Char)
    (hn : c ≠ 'n') (ht : c ≠ 't') (hf : c ≠ 'f') (hl : c ≠ '[')
    (ho : c ≠ '{') (hq : c ≠ '"') (hm : c ≠ '-')
    (hd : 0x30 ≤ c.toNat ∧ c.toNat ≤ 0x39) :
    parseValue (fuel + 1) (c :: tail) =
      match parseNum (c :: tail) with
      | some (n, rest) => some (Json.num n, rest)
      | none => none := by
  rw [parseValue.eq_10 fuel c tail
    (fun _ h => absurd h hn) (fun _ h => absurd h ht) (fun _ h => absurd h hf)
    (fun h => absurd h hl) (fun h => absurd h ho) (fun h => absurd h hq) (fun h => absurd h hm)]
  simp [hd]
  rfl

theorem parseValue_num (n : Num) (fuel : Nat) (rest : List Char) (h : NumStop rest) :
    parseValue (fuel + 1) (n.chars ++ rest) = some (.num n, rest) := by
  cases n with
  | mk neg intPart frac exp =>
      cases neg with
      | true =>
          simp only [Num.chars, ite_true, List.cons_append, List.nil_append]
          rw [parseValue.eq_9]
          have hnum := parseNum_chars ⟨true, intPart, frac, exp⟩ rest h
          simp only [Num.chars, ite_true, List.cons_append, List.nil_append, List.append_assoc] at hnum ⊢
          rw [hnum]
      | false =>
          cases intPart with
          | zero =>
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append, List.append_assoc]
              rw [parseValue_generic fuel '0' (fracChars frac ++ (expChars exp ++ rest))
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide)]
              have hnum := parseNum_chars ⟨false, NatLit.zero, frac, exp⟩ rest h
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append, List.append_assoc] at hnum ⊢
              rw [hnum]
          | nonzero first ds =>
              have hne : (⟨⟨first.val + 1, by omega⟩⟩ : Digit).val.val ≠ 0 := by
                have h : (⟨⟨first.val + 1, by omega⟩⟩ : Digit).val.val = first.val + 1 := rfl
                omega
              have hd := Digit.toChar_digit hne
              have hd' : 0x30 ≤ (Digit.toChar ⟨first.val + 1, by omega⟩).toNat ∧
                  (Digit.toChar ⟨first.val + 1, by omega⟩).toNat ≤ 0x39 := by omega
              have hnl := Digit.toChar_ne_literals ⟨⟨first.val + 1, by omega⟩⟩
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append, List.append_assoc]
              rw [parseValue_generic fuel (Digit.toChar ⟨first.val + 1, by omega⟩)
                (ds.map Digit.toChar ++ (fracChars frac ++ (expChars exp ++ rest)))
                hnl.1 hnl.2.1 hnl.2.2.1 hnl.2.2.2.1 hnl.2.2.2.2.1 hnl.2.2.2.2.2.1
                hnl.2.2.2.2.2.2 hd']
              have hnum := parseNum_chars ⟨false, NatLit.nonzero first ds, frac, exp⟩ rest h
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append, List.append_assoc] at hnum ⊢
              rw [hnum]


/-! ## First-character facts -/

theorem encodeString_cons_ne (s : String) (tail : List Char) :
    ∀ rest, encodeString s ++ tail = '}' :: rest → False := by
  intro rest heq
  unfold encodeString at heq
  simp only [List.cons_append] at heq
  injection heq with h _
  exact absurd h (by decide)

theorem Num.chars_cons_ne_bracket (n : Num) (tail : List Char) :
    ∀ rest, n.chars ++ tail = ']' :: rest → False := by
  intro rest heq
  cases n with
  | mk neg intPart frac exp =>
      cases neg with
      | true =>
          simp only [Num.chars, ite_true, List.cons_append, List.nil_append] at heq
          injection heq with h _
          exact absurd h (by decide)
      | false =>
          cases intPart with
          | zero =>
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append] at heq
              injection heq with h _
              exact absurd h (by decide)
          | nonzero first ds =>
              simp only [Num.chars, NatLit.chars, Bool.false_eq_true, ite_false,
                List.cons_append, List.nil_append] at heq
              injection heq with h _
              have hnat := Digit.toChar_toNat ⟨first.val + 1, by omega⟩
              have hlt := first.isLt
              rw [h] at hnat
              simp at hnat
              omega

theorem membersChars_cons_ne_brace (m : KV) (ms : List KV) (rest : List Char) :
    ∀ r, membersChars (m :: ms) ++ '}' :: rest = '}' :: r → False := by
  rcases m with ⟨k, v⟩
  intro r heq
  cases ms with
  | nil =>
      exact encodeString_cons_ne k (':' :: (Json.chars v ++ '}' :: rest)) r (by
        simpa [membersChars, KV.chars] using heq)
  | cons n ns =>
      exact encodeString_cons_ne k (':' :: (Json.chars v ++ ',' ::
        (membersChars (n :: ns) ++ '}' :: rest))) r (by
        simpa [membersChars, KV.chars, List.cons_append] using heq)

theorem Json.chars_cons_ne_bracket (j : Json) (tail : List Char) :
    ∀ rest, j.chars ++ tail = ']' :: rest → False := by
  intro rest heq
  cases j with
  | null =>
      simp [Json.chars] at heq
  | bool b =>
      cases b <;> simp [Json.chars] at heq
  | num n =>
      exact Num.chars_cons_ne_bracket n tail rest (by simpa [Json.chars] using heq)
  | str s =>
      simp [Json.chars, encodeString] at heq
  | arr xs =>
      simp [Json.chars] at heq
  | obj kvs =>
      simp [Json.chars] at heq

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

/-! ## String parsing -/

theorem parseStringChars_escapeChar (c : Char) (rest : List Char) :
    parseStringChars (escapeChar c ++ rest) =
      match parseStringChars rest with
      | some (cs, r) => some (c :: cs, r)
      | none => none := by
  by_cases hq : c = '"'
  · subst hq
    simp [escapeChar, parseStringChars]
    cases parseStringChars rest <;> rfl
  · by_cases hb : c = '\\'
    · subst hb
      simp [escapeChar, parseStringChars]
      cases parseStringChars rest <;> rfl
    · by_cases hc : c.toNat < 0x20
      · have hchar : Char.ofNat (c.toNat / 16 % 16 * 16 + c.toNat % 16) = c := by
          rw [← Char.toNat_inj]
          rw [Char.toNat_ofNat_of_lt]
          · omega
          · omega
        simp [escapeChar, hq, hb, hc, parseStringChars, hexVal_hexChar]
        split
        · rename_i hlt
          simp [hchar]
          cases parseStringChars rest <;> rfl
        · omega
      · simp [escapeChar, hq, hb, hc, parseStringChars]
        cases parseStringChars rest <;> rfl

theorem parseStringChars_escapeChars (cs : List Char) (rest : List Char) :
    parseStringChars (escapeChars cs ++ '"' :: rest) = some (cs, rest) := by
  induction cs with
  | nil => simp [escapeChars, parseStringChars]
  | cons c cs ih =>
      simp only [escapeChars]
      rw [List.append_assoc]
      rw [parseStringChars_escapeChar c (escapeChars cs ++ '"' :: rest)]
      simp [ih]

theorem parseString_encodeString (s : String) (rest : List Char) :
    parseString (encodeString s ++ rest) = some (s, rest) := by
  unfold encodeString parseString
  have h := parseStringChars_escapeChars s.toList rest
  simp [h]

end LeanJson
