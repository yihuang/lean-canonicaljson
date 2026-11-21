import LeanJson.Completeness

namespace LeanJson

/-- Bounds relating the parser fuel to the size of the canonical rendering.
The public fuel `parseFuel n = 4 * n + 20` is sufficient by construction. -/

def B1 (j : Json) : Prop := j.fuel ≤ parseFuel j.chars.length
def B2 (m : KV) : Prop :=
  (KV.value m).fuel ≤ parseFuel (KV.value m).chars.length
def B3 (xs : List Json) : Prop :=
  elemsFuel xs ≤ parseFuel (elemsChars xs).length + 2
def B4 (kvs : List KV) : Prop :=
  membersFuel kvs ≤ parseFuel (membersChars kvs).length + 2

theorem fuel_bound : ∀ j : Json, B1 j :=
  Json.rec (motive_1 := B1) (motive_2 := B2) (motive_3 := B3) (motive_4 := B4)
    (by simp [B1, Json.fuel, Json.chars, parseFuel])
    (by
      intro b
      cases b <;> simp [B1, Json.fuel, Json.chars, parseFuel])
    (by simp [B1, Json.fuel, Json.chars, parseFuel])
    (by simp [B1, Json.fuel, Json.chars, parseFuel])
    (by
      intro xs ih
      rw [B1, Json.fuel.eq_1, Json.chars.eq_6]
      simp [parseFuel] at ⊢
      rw [B3] at ih
      simp only [parseFuel] at ih
      omega)
    (by
      intro kvs ih
      rw [B1, Json.fuel.eq_2, Json.chars.eq_7]
      simp [parseFuel] at ⊢
      rw [B4] at ih
      simp only [parseFuel] at ih
      omega)
    (by
      intro k v ih
      exact ih)
    (by simp [B3, elemsFuel, parseFuel])
    (by
      intro head tail ihHead ihTail
      cases tail with
      | nil =>
          rw [B3, elemsFuel.eq_2, elemsFuel.eq_1, elemsChars.eq_2]
          simp [parseFuel] at ⊢
          rw [B1] at ihHead
          simp only [parseFuel] at ihHead
          omega
      | cons y ys =>
          rw [B3, elemsFuel.eq_2, elemsChars.eq_3]
          simp [parseFuel] at ⊢
          rw [B1] at ihHead
          simp only [parseFuel] at ihHead
          rw [B3] at ihTail
          simp only [parseFuel] at ihTail
          omega)
    (by simp [B4, membersFuel, parseFuel])
    (by
      intro head tail ihHead ihTail
      rcases head with ⟨k, v⟩
      cases tail with
      | nil =>
          rw [B4, membersFuel.eq_2, membersFuel.eq_1, membersChars.eq_2]
          simp [KV.chars, parseFuel] at ⊢
          rw [B2] at ihHead
          simp only [KV.value, parseFuel] at ihHead
          omega
      | cons m ms =>
          rw [B4, membersFuel.eq_2, membersChars.eq_3]
          simp [KV.chars, parseFuel] at ⊢
          rw [B2] at ihHead
          simp only [KV.value, parseFuel] at ihHead
          rw [B4] at ihTail
          simp only [parseFuel] at ihTail
          omega)

end LeanJson
