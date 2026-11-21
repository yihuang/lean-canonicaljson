/-
  Soundness of the strict JSON parser.

  `LeanJson.Completeness` proves that `parse` accepts the output of `render`.
  This file proves the converse: any input accepted by `parseValue` (and hence
  by `parse`/`parseChars`) is the canonical rendering of the value returned,
  and that value is well formed.  Combined with completeness this yields a
  complete characterisation of the accepted language (`parse_render_iff`) and
  hence the `render`/`parse` bijection advertised in the README.

  The main proof is a well-founded (strong) recursion on the parser fuel.
  The `Nodup` condition on object keys is *not* available to the members
  parser: it is enforced by `checkObj` at the enclosing object, which is why
  `MSound` below only claims well-formedness of the member values.
-/
import LeanJson.Roundtrip


namespace LeanJson

theorem Digit.ofChar?_some {c : Char} {d : Digit} (h : Digit.ofChar? c = some d) :
    Digit.toChar d = c := by
  unfold Digit.ofChar? at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    unfold Digit.toChar
    simp only []
    have harg : 0x30 + (c.toNat - 0x30) = c.toNat := by omega
    rw [harg, Char.ofNat_toNat]
  · exact absurd h (by simp)

theorem hexVal?_some {c : Char} {h : Fin 16} (hh : hexVal? c = some h) : hexChar h = c := by
  unfold hexVal? at hh
  split at hh
  · rename_i hc
    simp only [Option.some.injEq] at hh
    subst hh
    unfold hexChar
    have hlt : c.toNat - 0x30 < 10 := by omega
    simp only []
    rw [ite_eq_left hlt]
    have harg : 0x30 + (c.toNat - 0x30) = c.toNat := by omega
    rw [harg, Char.ofNat_toNat]
  · split at hh
    · rename_i hc
      simp only [Option.some.injEq] at hh
      subst hh
      unfold hexChar
      have hlt : ¬ (c.toNat - 0x37 < 10) := by omega
      simp only []
      rw [ite_eq_right hlt]
      have harg : 0x37 + (c.toNat - 0x37) = c.toNat := by omega
      rw [harg, Char.ofNat_toNat]
    · exact absurd hh (by simp)

theorem parseDigits_sound : ∀ (cs : List Char) (ds : List Digit) (rest : List Char),
    parseDigits cs = (ds, rest) → cs = ds.map Digit.toChar ++ rest := by
  intro cs
  induction cs with
  | nil =>
      intro ds rest h
      simp only [parseDigits.eq_2, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | cons c cs ih =>
      intro ds rest h
      rw [parseDigits.eq_1] at h
      split at h
      · rename_i d hd
        rcases hpd : parseDigits cs with ⟨ds', rest'⟩
        rw [hpd] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hcs := ih ds' rest' hpd
        simp only [List.map_cons, List.cons_append]
        rw [hcs, Digit.ofChar?_some hd]
      · rename_i hd
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

theorem parseNatLit_sound : ∀ (cs : List Char) (n : NatLit) (rest : List Char),
    parseNatLit cs = some (n, rest) → cs = n.chars ++ rest := by
  intro cs
  rcases cs with _ | ⟨c, cs⟩
  · intro n rest h
    rw [parseNatLit.eq_3] at h
    exact absurd h (by simp)
  · by_cases hz : c = '0'
    · subst hz
      intro n rest h
      rw [parseNatLit.eq_1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · intro n rest h
      rw [parseNatLit.eq_2 c cs (fun h0 => hz h0)] at h
      split at h
      · rename_i hc
        rcases hpd : parseDigits cs with ⟨ds, rest'⟩
        rw [hpd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hcs := parseDigits_sound cs ds rest' hpd
        simp only [NatLit.chars, List.cons_append]
        rw [hcs]
        have harg : 0x30 + ((c.toNat - 0x31) + 1) = c.toNat := by omega
        have : Digit.toChar ⟨(c.toNat - 0x31) + 1, by omega⟩ = c := by
          unfold Digit.toChar
          simp only []
          rw [harg, Char.ofNat_toNat]
        rw [this]
      · exact absurd h (by simp)

theorem parseFrac_sound (cs : List Char) (o : Option Frac) (rest : List Char)
    (h : parseFrac cs = (o, rest)) : cs = fracChars o ++ rest := by
  unfold parseFrac at h
  split at h
  case h_1 c rest' =>
    rcases hd : Digit.ofChar? c with _ | d
    · simp only [hd] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · simp only [hd] at h
      rcases hpd : parseDigits rest' with ⟨ds, rest''⟩
      simp only [hpd] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcs := parseDigits_sound rest' ds rest'' hpd
      simp only [fracChars, Frac.chars, List.cons_append]
      rw [hcs, Digit.ofChar?_some hd]
  case h_2 hne =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem parseExp_sound (cs : List Char) (o : Option (Bool × NatLit)) (rest : List Char)
    (h : parseExp cs = (o, rest)) : cs = expChars o ++ rest := by
  unfold parseExp at h
  split at h
  case h_1 cs' =>
    rcases hnl : parseNatLit cs' with _ | ⟨e, rest'⟩
    · simp only [hnl] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [expChars]
    · simp only [hnl] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcs := parseNatLit_sound cs' e rest' hnl
      simp only [expChars, List.cons_append, List.nil_append, ↓reduceIte]
      rw [hcs]
  case h_2 cs' hne =>
    rcases hnl : parseNatLit cs' with _ | ⟨e, rest'⟩
    · simp only [hnl] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [expChars]
    · simp only [hnl] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hcs := parseNatLit_sound cs' e rest' hnl
      simp only [expChars, Bool.false_eq_true, ite_false, List.cons_append,
        List.nil_append]
      rw [hcs]
  case h_3 hne1 hne2 =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem parseNum_sound (cs : List Char) (n : Num) (rest : List Char)
    (h : parseNum cs = some (n, rest)) : cs = n.chars ++ rest := by
  unfold parseNum at h
  split at h
  case h_1 cs' =>
    rcases hnl : parseNatLit cs' with _ | ⟨intPart, rest1⟩
    · simp only [hnl] at h; exact absurd h (by simp)
    · simp only [hnl] at h
      rcases hf : parseFrac rest1 with ⟨frac, rest2⟩
      simp only [hf] at h
      rcases he : parseExp rest2 with ⟨exp, rest3⟩
      simp only [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := parseNatLit_sound cs' intPart rest1 hnl
      have h2 := parseFrac_sound rest1 frac rest2 hf
      have h3 := parseExp_sound rest2 exp rest3 he
      simp only [Num.chars, ite_true, List.cons_append, List.nil_append,
        List.append_assoc]
      rw [h1, h2, h3]
  case h_2 x hne =>
    rcases hnl : parseNatLit cs with _ | ⟨intPart, rest1⟩
    · simp only [hnl] at h; exact absurd h (by simp)
    · simp only [hnl] at h
      rcases hf : parseFrac rest1 with ⟨frac, rest2⟩
      simp only [hf] at h
      rcases he : parseExp rest2 with ⟨exp, rest3⟩
      simp only [he] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := parseNatLit_sound cs intPart rest1 hnl
      have h2 := parseFrac_sound rest1 frac rest2 hf
      have h3 := parseExp_sound rest2 exp rest3 he
      simp only [Num.chars, Bool.false_eq_true, ite_false, List.nil_append,
        List.append_assoc]
      rw [h1, h2, h3]

theorem escapeChar_ofNat_hex (h₁ h₂ : Fin 16) (hn : h₁.val * 16 + h₂.val < 0x20) :
    escapeChar (Char.ofNat (h₁.val * 16 + h₂.val)) =
      ['\\', 'u', '0', '0', hexChar h₁, hexChar h₂] := by
  have htoNat : (Char.ofNat (h₁.val * 16 + h₂.val)).toNat = h₁.val * 16 + h₂.val :=
    Char.toNat_ofNat_of_lt _ (by omega)
  have hnq : Char.ofNat (h₁.val * 16 + h₂.val) ≠ '"' := by
    intro heq
    have := congrArg Char.toNat heq
    simp only [htoNat] at this
    have hq : (('"' : Char)).toNat = 0x22 := rfl
    omega
  have hnb : Char.ofNat (h₁.val * 16 + h₂.val) ≠ '\\' := by
    intro heq
    have := congrArg Char.toNat heq
    simp only [htoNat] at this
    have hb : (('\\' : Char)).toNat = 0x5C := rfl
    omega
  simp only [escapeChar, htoNat, ite_eq_right hnq, ite_eq_right hnb, ite_eq_left hn,
    List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_⟩
  · congr 1
    apply Fin.ext
    simp only
    omega
  · congr 1
    apply Fin.ext
    simp only
    omega

theorem escapeChar_quote : escapeChar '"' = ['\\', '"'] := by decide

theorem escapeChar_backslash : escapeChar '\\' = ['\\', '\\'] := by decide

theorem parseStringChars_sound : ∀ (n : Nat) (cs : List Char), cs.length ≤ n →
    ∀ (cs' rest : List Char), parseStringChars cs = some (cs', rest) →
      cs = escapeChars cs' ++ '"' :: rest := by
  intro n
  induction n with
  | zero =>
      intro cs hlen cs' rest h
      cases cs with
      | nil => simp [parseStringChars] at h
      | cons c t => simp at hlen
  | succ n ih =>
      intro cs hlen cs' rest h
      unfold parseStringChars at h
      split at h
      case h_1 => simp at h
      case h_2 t =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [escapeChars]
      case h_3 r =>
          rcases hsr : parseStringChars r with _ | ⟨cs'', r''⟩
          · simp only [hsr] at h; exact absurd h (by simp)
          · simp only [hsr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ih' := ih r (by simp [List.length_cons] at hlen; omega) cs'' r'' hsr
            simp only [escapeChars, escapeChar, List.cons_append, List.nil_append,
              ↓reduceIte]
            rw [ih']
      case h_4 r =>
          rcases hsr : parseStringChars r with _ | ⟨cs'', r''⟩
          · simp only [hsr] at h; exact absurd h (by simp)
          · simp only [hsr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have ih' := ih r (by simp [List.length_cons] at hlen; omega) cs'' r'' hsr
            simp only [escapeChars]
            rw [escapeChar_backslash, ih']
            simp
      case h_5 c₁ c₂ r =>
          rcases h1 : hexVal? c₁ with _ | h₁
          · simp only [h1] at h; exact absurd h (by simp)
          · rcases h2 : hexVal? c₂ with _ | h₂
            · simp only [h1, h2] at h; exact absurd h (by simp)
            · simp only [h1, h2] at h
              split at h
              case isTrue hn =>
                rcases hsr : parseStringChars r with _ | ⟨cs'', r''⟩
                · simp only [hsr] at h; exact absurd h (by simp)
                · simp only [hsr] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have ih' := ih r (by simp [List.length_cons] at hlen; omega) cs'' r'' hsr
                  simp only [escapeChars]
                  rw [escapeChar_ofNat_hex h₁ h₂ hn, hexVal?_some h1, hexVal?_some h2, ih']
                  simp
              case isFalse hn => simp at h
      case h_6 t h1 h2 h3 => simp at h
      case h_7 c t h1 h2 h3 h4 h5 =>
          split at h
          case isTrue hlt => simp at h
          case isFalse hlt =>
            rcases hsr : parseStringChars t with _ | ⟨cs'', r''⟩
            · simp only [hsr] at h; exact absurd h (by simp)
            · simp only [hsr] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have ih' := ih t (by simp [List.length_cons] at hlen; omega) cs'' r'' hsr
              have hne1 : ¬ (c = '"') := h1
              have hne2 : ¬ (c = '\\') := h5
              simp only [escapeChars, escapeChar, hne1, hne2, hlt, List.cons_append,
                List.nil_append, ↓reduceIte]
              rw [ih']

theorem parseString_sound (cs : List Char) (s : String) (rest : List Char)
    (h : parseString cs = some (s, rest)) : cs = encodeString s ++ rest := by
  unfold parseString at h
  split at h
  case h_1 rest' =>
    rcases hsc : parseStringChars rest' with _ | ⟨cs', r'⟩
    · simp only [hsc] at h; exact absurd h (by simp)
    · simp only [hsc] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsnd := parseStringChars_sound rest'.length rest' (Nat.le_refl _) cs' r' hsc
      simp only [encodeString, List.cons_append]
      rw [hsnd]
      simp [List.append_assoc]
  case h_2 hne => exact absurd h (by simp)

theorem checkObj_sound {kvs kvs' : List KV} (h : checkObj kvs = some kvs') :
    kvs' = kvs ∧ (kvs.map KV.key).Nodup := by
  unfold checkObj at h
  split at h
  · rename_i hnd
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, hnd⟩
  · exact absurd h (by simp)

/-! ## Soundness of the value parser

The completeness theorems (`parse_render`) show that the printer's output is
accepted.  The results below establish the converse direction: whatever the
parser accepts is the canonical rendering of the value it returns, and that
value is well formed.  Together these give a complete characterisation of the
accepted language (`parse_render_iff`). -/

theorem parseElems_nil (fuel : Nat) (cs : List Char) (rest : List Char)
    (h : parseElems fuel cs = some ([], rest)) : cs = ']' :: rest := by
  cases fuel with
  | zero => exact absurd h (by simp [parseElems])
  | succ f =>
    unfold parseElems at h
    split at h
    case h_1 r =>
      have hpair : ([], r) = ([], rest) := Option.some.inj h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨-, rfl⟩ := hpair
      rfl
    case h_2 hne =>
      rcases hv : parseValue f cs with _ | ⟨v, rest1⟩
      · simp only [hv] at h; exact absurd h (by simp)
      · simp only [hv] at h
        split at h
        case h_1 r => exact absurd (Option.some.inj h) (by simp)
        case h_2 r =>
          split at h
          case h_1 rr => exact absurd h (by simp)
          case h_2 hne' =>
            rcases he : parseElems f r with _ | ⟨xs', rest''⟩
            · simp only [he] at h; exact absurd h (by simp)
            · simp only [he] at h
              exact absurd (Option.some.inj h) (by simp)
        case h_3 hne3 => exact absurd h (by simp)

theorem parseMembers_nil (fuel : Nat) (cs : List Char) (rest : List Char)
    (h : parseMembers fuel cs = some ([], rest)) : cs = '}' :: rest := by
  cases fuel with
  | zero => exact absurd h (by simp [parseMembers])
  | succ f =>
    unfold parseMembers at h
    split at h
    case h_1 r =>
      have hpair : ([], r) = ([], rest) := Option.some.inj h
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨-, rfl⟩ := hpair
      rfl
    case h_2 hne =>
      rcases hs : parseString cs with _ | ⟨k, rest1⟩
      · simp only [hs] at h; exact absurd h (by simp)
      · simp only [hs] at h
        split at h
        case h_1 r2 =>
          rcases hv : parseValue f r2 with _ | ⟨v, rest3⟩
          · simp only [hv] at h; exact absurd h (by simp)
          · simp only [hv] at h
            split at h
            case h_1 r' => exact absurd (Option.some.inj h) (by simp)
            case h_2 r' =>
              split at h
              case h_1 rr => exact absurd h (by simp)
              case h_2 hne'' =>
                rcases he : parseMembers f r' with _ | ⟨ms, rest''⟩
                · simp only [he] at h; exact absurd h (by simp)
                · simp only [he] at h
                  exact absurd (Option.some.inj h) (by simp)
            case h_3 hne3 => exact absurd h (by simp)
        case h_2 hne2 => exact absurd h (by simp)

/-- A value parser success consumes exactly the canonical rendering. -/
def VSound (fuel : Nat) : Prop :=
  ∀ (cs : List Char) (j : Json) (rest : List Char),
    parseValue fuel cs = some (j, rest) → j.WF ∧ cs = j.chars ++ rest

def ESound (fuel : Nat) : Prop :=
  ∀ (cs : List Char) (xs : List Json) (rest : List Char),
    parseElems fuel cs = some (xs, rest) →
      (∀ x ∈ xs, x.WF) ∧ cs = elemsChars xs ++ ']' :: rest

/-- Note that no `Nodup` claim is made here: duplicate keys are rejected only
by `checkObj`, i.e. at the enclosing object. -/
def MSound (fuel : Nat) : Prop :=
  ∀ (cs : List Char) (kvs : List KV) (rest : List Char),
    parseMembers fuel cs = some (kvs, rest) →
      (∀ m ∈ kvs, (KV.value m).WF) ∧ cs = membersChars kvs ++ '}' :: rest

theorem sound_aux : ∀ fuel, VSound fuel ∧ ESound fuel ∧ MSound fuel := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    have ihV : ∀ m, m < fuel → VSound m := fun m hm => (ih m hm).1
    have ihE : ∀ m, m < fuel → ESound m := fun m hm => (ih m hm).2.1
    have ihM : ∀ m, m < fuel → MSound m := fun m hm => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro cs j rest h
      cases fuel with
      | zero => exact absurd h (by simp [parseValue])
      | succ f =>
        have hV := ihV f (by omega)
        have hE := ihE f (by omega)
        have hM := ihM f (by omega)
        unfold parseValue at h
        split at h
        case h_1 => simp at h
        case h_2 r =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Json.WF, Json.chars]
        case h_3 r =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Json.WF, Json.chars]
        case h_4 r =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [Json.WF, Json.chars]
        case h_5 r =>
          rcases he : parseElems f r with _ | ⟨xs, rest'⟩
          · simp only [he] at h; exact absurd h (by simp)
          · simp only [he] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hwf, hcs⟩ := hE r xs rest' he
            refine ⟨?_, ?_⟩
            · simpa [Json.WF] using hwf
            · simp only [Json.chars, List.cons_append]
              rw [hcs]
              simp [List.append_assoc]
        case h_6 r =>
          rcases hm : parseMembers f r with _ | ⟨kvs, rest'⟩
          · simp only [hm] at h; exact absurd h (by simp)
          · simp only [hm] at h
            rcases hc : checkObj kvs with _ | kvs'
            · simp only [hc] at h; exact absurd h (by simp)
            · simp only [hc] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hwf, hcs⟩ := hM r kvs rest' hm
              obtain ⟨hkvs, hnd⟩ := checkObj_sound hc
              subst hkvs
              refine ⟨?_, ?_⟩
              · simpa [Json.WF] using ⟨hnd, hwf⟩
              · simp only [Json.chars, List.cons_append]
                rw [hcs]; simp [List.append_assoc]
        case h_7 tail =>
          rcases hs : parseString ('"' :: tail) with _ | ⟨s, rest'⟩
          · simp only [hs] at h; exact absurd h (by simp)
          · simp only [hs] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simp [Json.WF], ?_⟩
            have hstr := parseString_sound _ s rest' hs
            simpa [Json.chars] using hstr
        case h_8 tail =>
          rcases hn : parseNum ('-' :: tail) with _ | ⟨n, rest'⟩
          · simp only [hn] at h; exact absurd h (by simp)
          · simp only [hn] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simp [Json.WF], ?_⟩
            have hnum := parseNum_sound _ n rest' hn
            simpa [Json.chars] using hnum
        case h_9 c tail h1 h2 h3 h4 h5 h6 h7 =>
          split at h
          case isTrue hd =>
            rcases hn : parseNum (c :: tail) with _ | ⟨n, rest'⟩
            · simp only [hn] at h; exact absurd h (by simp)
            · simp only [hn] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by simp [Json.WF], ?_⟩
              have hnum := parseNum_sound _ n rest' hn
              simpa [Json.chars] using hnum
          case isFalse hd => simp at h
    · intro cs xs rest h
      cases fuel with
      | zero => exact absurd h (by simp [parseElems])
      | succ f =>
        have hV := ihV f (by omega)
        have hE := ihE f (by omega)
        unfold parseElems at h
        split at h
        case h_1 r =>
          have hpair : ([], r) = (xs, rest) := Option.some.inj h
          simp only [Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          refine ⟨?_, ?_⟩
          · intro x hx; simp at hx
          · simp [elemsChars]
        case h_2 hne =>
          rcases hv : parseValue f cs with _ | ⟨v, rest1⟩
          · simp only [hv] at h; exact absurd h (by simp)
          · simp only [hv] at h
            split at h
            case h_1 r =>
              have hpair : ([v], r) = (xs, rest) := Option.some.inj h
              simp only [Prod.mk.injEq] at hpair
              obtain ⟨rfl, rfl⟩ := hpair
              obtain ⟨hwf, hcs⟩ := hV cs v (']' :: r) hv
              refine ⟨?_, ?_⟩
              · intro x hx
                simp only [List.mem_singleton] at hx
                subst hx; exact hwf
              · simp only [elemsChars]
                rw [hcs]
            case h_2 r =>
              split at h
              case h_1 rr => exact absurd h (by simp)
              case h_2 hne2 =>
                rcases he : parseElems f r with _ | ⟨xs', rest''⟩
                · simp only [he] at h; exact absurd h (by simp)
                · simp only [he] at h
                  have hpair : (v :: xs', rest'') = (xs, rest) := Option.some.inj h
                  simp only [Prod.mk.injEq] at hpair
                  obtain ⟨rfl, rfl⟩ := hpair
                  obtain ⟨hwf, hcs⟩ := hV cs v (',' :: r) hv
                  obtain ⟨hwf', hcs'⟩ := hE r xs' rest'' he
                  have hne_nil : xs' ≠ [] := by
                    intro hnil
                    subst hnil
                    exact hne2 rest'' (parseElems_nil f r rest'' he)
                  refine ⟨?_, ?_⟩
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · exact hwf
                    · exact hwf' x hx'
                  · cases xs' with
                    | nil => exact absurd rfl hne_nil
                    | cons y ys =>
                      simp only [elemsChars]
                      rw [hcs, hcs']
                      simp [List.append_assoc]
            case h_3 hne3 => exact absurd h (by simp)
    · intro cs kvs rest h
      cases fuel with
      | zero => exact absurd h (by simp [parseMembers])
      | succ f =>
        have hV := ihV f (by omega)
        have hM := ihM f (by omega)
        unfold parseMembers at h
        split at h
        case h_1 r =>
          have hpair : ([], r) = (kvs, rest) := Option.some.inj h
          simp only [Prod.mk.injEq] at hpair
          obtain ⟨rfl, rfl⟩ := hpair
          refine ⟨?_, ?_⟩
          · intro m hm; simp at hm
          · simp [membersChars]
        case h_2 hne =>
          rcases hs : parseString cs with _ | ⟨k, rest1⟩
          · simp only [hs] at h; exact absurd h (by simp)
          · simp only [hs] at h
            split at h
            case h_1 r2 =>
              rcases hv : parseValue f r2 with _ | ⟨v, rest3⟩
              · simp only [hv] at h; exact absurd h (by simp)
              · simp only [hv] at h
                split at h
                case h_1 r' =>
                  have hpair : ([KV.mk k v], r') = (kvs, rest) := Option.some.inj h
                  simp only [Prod.mk.injEq] at hpair
                  obtain ⟨rfl, rfl⟩ := hpair
                  obtain ⟨hwf, hcs⟩ := hV r2 v ('}' :: r') hv
                  have hstr := parseString_sound cs k (':' :: r2) hs
                  refine ⟨?_, ?_⟩
                  · intro m hm
                    simp only [List.mem_singleton] at hm
                    subst hm; exact hwf
                  · simp only [membersChars, KV.chars]
                    rw [hstr, hcs]
                    simp [List.append_assoc]
                case h_2 r' =>
                  split at h
                  case h_1 rr => exact absurd h (by simp)
                  case h_2 hne2 =>
                    rcases he : parseMembers f r' with _ | ⟨ms, rest''⟩
                    · simp only [he] at h; exact absurd h (by simp)
                    · simp only [he] at h
                      have hpair : (KV.mk k v :: ms, rest'') = (kvs, rest) :=
                        Option.some.inj h
                      simp only [Prod.mk.injEq] at hpair
                      obtain ⟨rfl, rfl⟩ := hpair
                      obtain ⟨hwf, hcs⟩ := hV r2 v (',' :: r') hv
                      obtain ⟨hwf', hcs'⟩ := hM r' ms rest'' he
                      have hstr := parseString_sound cs k (':' :: r2) hs
                      have hne_nil : ms ≠ [] := by
                        intro hnil
                        subst hnil
                        exact hne2 rest'' (parseMembers_nil f r' rest'' he)
                      refine ⟨?_, ?_⟩
                      · intro m hm
                        rcases List.mem_cons.mp hm with rfl | hm'
                        · exact hwf
                        · exact hwf' m hm'
                      · cases ms with
                        | nil => exact absurd rfl hne_nil
                        | cons n ns =>
                          simp only [membersChars]
                          rw [hstr, hcs, hcs']
                          simp [KV.chars, List.append_assoc]
                case h_3 hne3 => exact absurd h (by simp)
            case h_2 hne2 => exact absurd h (by simp)

theorem sound (fuel : Nat) : VSound fuel ∧ ESound fuel ∧ MSound fuel := sound_aux fuel

/-! ## Corollaries: the accepted language is exactly the canonical language -/

theorem parseWithFuel_sound {fuel : Nat} {cs : List Char} {j : Json}
    (h : parseWithFuel fuel cs = some j) : j.WF ∧ cs = j.chars := by
  unfold parseWithFuel at h
  rcases hv : parseValue fuel cs with _ | ⟨j', rest⟩
  · simp only [hv] at h; exact absurd h (by simp)
  · rcases rest with _ | ⟨c, r⟩
    · simp only [hv] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hwf, hcs⟩ := (sound fuel).1 cs j' [] hv
      exact ⟨hwf, by simpa using hcs⟩
    · simp only [hv] at h; exact absurd h (by simp)

/-- Parsing the canonical character encoding of a value can only succeed with
that very value (and only if it is well formed). -/
theorem parseChars_sound {cs : List Char} {j : Json} (h : parseChars cs = some j) :
    j.WF ∧ cs = j.chars :=
  parseWithFuel_sound h

/-- **Soundness.**  Every successfully parsed document is exactly the canonical
rendering of a well-formed value. -/
theorem parse_sound {s : String} {j : Json} (h : parse s = some j) :
    j.WF ∧ s = j.render := by
  obtain ⟨hwf, hcs⟩ := parseWithFuel_sound h
  refine ⟨hwf, ?_⟩
  have : s.toList = j.chars := hcs
  rw [← String.ofList_toList (s := s), this]
  rfl

/-- Character-level characterisation of the accepted language. -/
theorem parseChars_iff (cs : List Char) (j : Json) :
    parseChars cs = some j ↔ j.WF ∧ cs = j.chars := by
  constructor
  · intro h
    exact parseChars_sound h
  · rintro ⟨hwf, rfl⟩
    exact parseChars_chars j hwf

/-- The parser accepts exactly the canonical texts of well-formed values. -/
theorem parse_render_iff (s : String) (j : Json) :
    parse s = some j ↔ j.WF ∧ j.render = s := by
  constructor
  · intro h
    obtain ⟨hwf, hs⟩ := parse_sound h
    exact ⟨hwf, hs.symm⟩
  · rintro ⟨hwf, rfl⟩
    exact parse_render j hwf

/-- The language accepted by the parser is precisely the range of `render` on
well-formed values. -/
theorem parse_some_iff (s : String) :
    (∃ j : Json, parse s = some j) ↔ ∃ j : Json, j.WF ∧ j.render = s := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (parse_render_iff s j).1 hj⟩
  · rintro ⟨j, hwf, hs⟩
    exact ⟨j, (parse_render_iff s j).2 ⟨hwf, hs⟩⟩

/-- Numbers have no well-formedness side condition, so every canonical number
literal round-trips. -/
theorem parse_num_render (n : Num) : parse n.render = some (.num n) := by
  have hchars : parse n.render = parseChars n.chars := by
    simp [parse, parseChars, Num.render, String.toList_ofList]
  rw [hchars, ← Json.chars.eq_4]
  exact parseChars_chars (.num n) (by simp [Json.WF])

/-- Likewise for canonical string literals. -/
theorem parse_string_render (s : String) :
    parse (String.ofList (encodeString s)) = some (.str s) := by
  have hchars : parse (String.ofList (encodeString s)) = parseChars (encodeString s) := by
    simp [parse, parseChars, String.toList_ofList]
  rw [hchars, ← Json.chars.eq_5]
  exact parseChars_chars (.str s) (by simp [Json.WF])

/-- The parser is injective on the language it accepts (it is a function, and
every accepted document has a unique rendering). -/
theorem parse_inj {s : String} {j k : Json} (hj : parse s = some j) (hk : parse s = some k) :
    j = k := by
  rw [hj] at hk
  exact Option.some.inj hk

/-- Two canonical texts with the same parse are equal. -/
theorem canonical_texts_inj {s t : String} {j : Json}
    (hs : parse s = some j) (ht : parse t = some j) : s = t := by
  obtain ⟨-, h1⟩ := parse_sound hs
  obtain ⟨-, h2⟩ := parse_sound ht
  rw [h1, h2]

/-- The strengthened bijection: `parse` and `render` are mutually inverse
between well-formed values and canonical texts, in both directions. -/
theorem parse_render_bijection_strong :
    (∀ j : { j : Json // j.WF }, parse j.val.render = some j.val) ∧
    (∀ (s : String) (j : Json), parse s = some j → j.WF ∧ j.render = s) ∧
    (∀ j k : { j : Json // j.WF }, j.val.render = k.val.render → j = k) := by
  refine ⟨fun j => parse_render j.val j.property, fun s j h => (parse_sound h).imp_right Eq.symm, ?_⟩
  intro j k h
  exact Subtype.ext (render_injective j.property k.property h)

end LeanJson
