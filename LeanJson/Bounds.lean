import LeanJson.Completeness

set_option linter.unusedSimpArgs false

namespace LeanJson

def B1 (j : Json) : Prop := j.fuel ≤ 1000 * j.chars.length + 1000000
def B2 (m : KV) : Prop :=
  (KV.value m).fuel ≤ 1000 * (KV.value m).chars.length + 1000000
def B3 (xs : List Json) : Prop :=
  elemsFuel xs ≤ 1000 * (elemsChars xs).length + 1000010
def B4 (kvs : List KV) : Prop :=
  membersFuel kvs ≤ 1000 * (membersChars kvs).length + 1000010

theorem fuel_bound : ∀ j : Json, B1 j :=
  Json.rec (motive_1 := B1) (motive_2 := B2) (motive_3 := B3) (motive_4 := B4)
    (by simp [B1, Json.fuel, Json.chars])
    (by
      intro b
      cases b <;> simp [B1, Json.fuel, Json.chars])
    (by simp [B1, Json.fuel, Json.chars])
    (by simp [B1, Json.fuel, Json.chars])
    (by
      intro xs ih
      rw [B1, Json.fuel.eq_1, Json.chars.eq_6]
      simp [B1] at ⊢
      rw [B3] at ih
      omega)
    (by
      intro kvs ih
      rw [B1, Json.fuel.eq_2, Json.chars.eq_7]
      simp [B1] at ⊢
      rw [B4] at ih
      omega)
    (by
      intro k v ih
      exact ih)
    (by simp [B3, elemsFuel])
    (by
      intro head tail ihHead ihTail
      cases tail with
      | nil =>
          rw [B3, elemsFuel.eq_2, elemsFuel.eq_1, elemsChars.eq_2]
          simp [B3] at ⊢
          rw [B1] at ihHead
          omega
      | cons y ys =>
          rw [B3, elemsFuel.eq_2, elemsChars.eq_3]
          simp [B3] at ⊢
          rw [B1] at ihHead
          rw [B3] at ihTail
          omega)
    (by simp [B4, membersFuel])
    (by
      intro head tail ihHead ihTail
      rcases head with ⟨k, v⟩
      cases tail with
      | nil =>
          rw [B4, membersFuel.eq_2, membersFuel.eq_1, membersChars.eq_2]
          simp [B4, KV.chars] at ⊢
          rw [B2] at ihHead
          simp [KV.value] at ihHead
          omega
      | cons m ms =>
          rw [B4, membersFuel.eq_2, membersChars.eq_3]
          simp [B4, KV.chars] at ⊢
          rw [B2] at ihHead
          simp [KV.value] at ihHead
          rw [B4] at ihTail
          omega)

end LeanJson
