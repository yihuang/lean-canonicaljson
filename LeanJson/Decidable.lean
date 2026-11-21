/-
  A computable well-formedness check for `Json`, and a `Decidable` instance for
  `Json.WF`.

  `Json.WF` itself is defined by well-founded recursion, so it does not reduce
  definitionally; `wfB` is the executable version (used by `#eval` and by
  compiled code, e.g. `if h : j.WF then ...` via the instance below).
-/
import LeanJson.Basic

namespace LeanJson

mutual
  /-- Computable well-formedness check: object keys are unique at every level. -/
  def wfB : Json → Bool
    | .null | .bool _ | .num _ | .str _ => true
    | .arr xs => wfList xs
    | .obj kvs => decide (kvs.map KV.key).Nodup && wfKVs kvs
  termination_by j => sizeOf j
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- `wfB` on every element of a list. -/
  def wfList : List Json → Bool
    | [] => true
    | x :: xs => wfB x && wfList xs
  termination_by xs => sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals omega

  /-- `wfB` on every member value of a list of object members. -/
  def wfKVs : List KV → Bool
    | [] => true
    | m :: ms => wfB (KV.value m) && wfKVs ms
  termination_by ms => sizeOf ms
  decreasing_by
    all_goals simp_wf
    have h₁ : sizeOf m.value < sizeOf m := by cases m; simp [KV.value]; omega
    all_goals omega
end

/-- `wfB` decides `Json.WF`. -/
theorem wfB_iff : ∀ j : Json, wfB j = true ↔ j.WF :=
  Json.rec (motive_1 := fun j => wfB j = true ↔ j.WF)
    (motive_2 := fun m => wfB (KV.value m) = true ↔ (KV.value m).WF)
    (motive_3 := fun xs => wfList xs = true ↔ ∀ x ∈ xs, x.WF)
    (motive_4 := fun kvs => wfKVs kvs = true ↔ ∀ m ∈ kvs, (KV.value m).WF)
    (by simp [wfB, Json.WF])
    (by intro b; cases b <;> simp [wfB, Json.WF])
    (by simp [wfB, Json.WF])
    (by simp [wfB, Json.WF])
    (by intro xs ih; simpa [wfB, Json.WF] using ih)
    (by
      intro kvs ih
      simp only [wfB, Json.WF, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.2 h2⟩⟩)
    (by intro k v ih; exact ih)
    (by simp [wfList])
    (by
      intro head tail ihHead ihTail
      simp only [wfList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨ihHead.1 h1, ihTail.1 h2⟩,
             fun ⟨h1, h2⟩ => ⟨ihHead.2 h1, ihTail.2 h2⟩⟩)
    (by simp [wfKVs])
    (by
      intro head tail ihHead ihTail
      simp only [wfKVs, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨ihHead.1 h1, ihTail.1 h2⟩,
             fun ⟨h1, h2⟩ => ⟨ihHead.2 h1, ihTail.2 h2⟩⟩)

/-- `Json.WF` is decidable.  The decision procedure is `wfB`, so it can also be
used in compiled code. -/
instance : DecidablePred Json.WF := fun j =>
  decidable_of_iff (wfB j = true) (wfB_iff j)

/-- `wfB` accepts exactly well-formed values. -/
theorem wfB_eq_true_iff {j : Json} : wfB j = true ↔ j.WF := wfB_iff j

end LeanJson
