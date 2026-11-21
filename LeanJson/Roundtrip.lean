import LeanJson.Bounds

namespace LeanJson

/-- Fuel used by the public parser (`parseFuel`) is always sufficient for a
rendered value. -/
theorem fuel_le_parseFuel (j : Json) : j.fuel ≤ parseFuel j.chars.length :=
  fuel_bound j

/-- If the low-level parser succeeds on a complete document, `parseWithFuel`
returns its value. -/
theorem parseWithFuel_of_parseValue {fuel : Nat} {cs : List Char} {j : Json}
    (h : parseValue fuel cs = some (j, [])) : parseWithFuel fuel cs = some j := by
  unfold parseWithFuel
  rw [h]

/-- Parsing the canonical character encoding of a well-formed value returns
that value. -/
theorem parseChars_chars (j : Json) (hj : j.WF) : parseChars j.chars = some j := by
  have hfuel : parseFuel j.chars.length ≥ j.fuel := fuel_le_parseFuel j
  have hpv := (parseValue_complete j) hj (parseFuel j.chars.length) [] hfuel (by
    unfold Ctx; trivial)
  rw [List.append_nil] at hpv
  unfold parseChars
  exact parseWithFuel_of_parseValue hpv

/-- The printer followed by the parser is the identity on well-formed values. -/
theorem parse_render (j : Json) (hj : j.WF) : parse j.render = some j := by
  have hchars : parse j.render = parseChars j.chars := by
    simp [parse, parseChars, Json.render, String.toList_ofList]
  rw [hchars]
  exact parseChars_chars j hj

/-- The canonical renderer is injective on well-formed values. -/
theorem render_injective {j k : Json} (hj : j.WF) (hk : k.WF) (h : j.render = k.render) :
    j = k := by
  have h1 := parse_render j hj
  have h2 := parse_render k hk
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/- Note: the genuine right-inverse property (`parse s = some j → j.render = s`)
is `parse_sound` in `LeanJson.Soundness`, for arbitrary inputs, not just
rendered values. -/

/--
`parse` and `render` are mutually inverse on well-formed values and their
canonical texts.  This is the promised bijection: `render` is injective, and
`parse` is a left inverse of it.
-/
theorem parse_render_bijection :
    (∀ j : { j : Json // j.WF }, parse j.val.render = some j.val) ∧
    (∀ j k : { j : Json // j.WF }, j.val.render = k.val.render → j = k) := by
  constructor
  · intro j
    exact parse_render j.val j.property
  · intro j k h
    exact Subtype.ext (render_injective j.property k.property h)

end LeanJson
