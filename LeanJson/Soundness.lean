/-
  Soundness: whatever the parser accepts is well formed and is exactly the
  canonical rendering of the value it returns.

  The public parser checks both that the parsed value is well formed (`wfB`)
  and that its canonical rendering is the input text, so soundness reduces to
  the correctness of those two checks; `parse_sound` below combines them.
-/
import LeanJson.Proofs
import LeanJson.Decidable
import LeanJson.Roundtrip

namespace LeanJson

/-- The parser only accepts canonical texts of well-formed values. -/
theorem parseChars_sound {cs : List Char} {j : Json} (h : parseChars cs = some j) :
    j.WF ∧ j.chars = cs := by
  unfold parseChars parseWithFuel at h
  cases hpv : parseValue (parseFuel cs.length) cs with
  | none => rw [hpv] at h; simp at h
  | some p =>
      rw [hpv] at h
      dsimp only at h
      by_cases hcond : p.2 = ([] : List Char) ∧ (wfB p.1 && p.1.chars == cs) = true
      · rw [ite_eq_left hcond] at h
        simp only [Option.some.injEq] at h
        obtain ⟨-, hcheck⟩ := hcond
        rw [Bool.and_eq_true] at hcheck
        subst j
        exact ⟨wfB_iff p.1 |>.1 hcheck.1, by simpa using hcheck.2⟩
      · rw [ite_eq_right hcond] at h
        simp at h

/-- Soundness of the public parser: the input is exactly the canonical
rendering of a well-formed value. -/
theorem parse_sound {s : String} {j : Json} (h : parse s = some j) :
    j.WF ∧ j.render = s := by
  have h' : parseChars s.toList = some j := h
  obtain ⟨hwf, hchars⟩ := parseChars_sound h'
  refine ⟨hwf, ?_⟩
  rw [Json.render, hchars, String.ofList_toList]

/-- The parser accepts a document iff it is the canonical rendering of a
well-formed value. -/
theorem parse_render_iff (s : String) (j : Json) :
    parse s = some j ↔ j.WF ∧ j.render = s := by
  constructor
  · intro h
    exact parse_sound h
  · rintro ⟨hwf, hs⟩
    rw [← hs]
    exact parse_render j hwf

/-- Some value parses iff the input is the canonical text of a well-formed
value. -/
theorem parse_some_iff (s : String) :
    (∃ j, parse s = some j) ↔ ∃ j : Json, j.WF ∧ j.render = s := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, parse_sound hj⟩
  · rintro ⟨j, hwf, hs⟩
    rw [← hs]
    exact ⟨j, parse_render j hwf⟩

/-- The same statement at the level of character lists. -/
theorem parseChars_iff (cs : List Char) (j : Json) :
    parseChars cs = some j ↔ j.WF ∧ j.chars = cs := by
  constructor
  · intro h
    exact parseChars_sound h
  · rintro ⟨hwf, hcs⟩
    rw [← hcs]
    exact parseChars_chars j hwf

end LeanJson
