/-
  `wfB` decides `Json.WF`.

  `Json.WF` is defined by well-founded recursion, so it does not reduce
  definitionally; `wfB` is the executable version used by the parser and by
  compiled code (`if h : j.WF then ...` uses the `Decidable` instance below).
-/
import LeanJson.Basic

namespace LeanJson

namespace JStr

theorem wfB_iff (s : JStr) : wfB s = true ↔ WF s := by
  unfold wfB WF
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    simpa using h c hc
  · intro h c hc
    simp [h c hc]

end JStr

theorem Num.wfB_iff (n : Num) : n.wfB = true ↔ n.WF := by
  unfold wfB
  exact decide_eq_true_iff

theorem wfB_iff : ∀ j : Json, wfB j = true ↔ j.WF :=
  Json.rec (motive_1 := fun j => wfB j = true ↔ j.WF)
    (motive_2 := fun m => wfKV m = true ↔ JStr.WF (KV.key m) ∧ (KV.value m).WF)
    (motive_3 := fun xs => wfList xs = true ↔ ∀ x ∈ xs, x.WF)
    (motive_4 := fun kvs => wfKVs kvs = true ↔
      ∀ m ∈ kvs, JStr.WF (KV.key m) ∧ (KV.value m).WF)
    (by simp [wfB, Json.WF])
    (by intro b; cases b <;> simp [wfB, Json.WF])
    (by intro n; simp [wfB, Json.WF, Num.wfB_iff])
    (by intro s; simp [wfB, Json.WF, JStr.wfB_iff])
    (by intro xs ih; simpa [wfB, Json.WF] using ih)
    (by
      intro kvs ih
      simp only [wfB, Json.WF, Bool.and_eq_true, sortedKeysB_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun m hm => (ih.1 h2 m hm).1, fun m hm => (ih.1 h2 m hm).2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, ih.2 (fun m hm => ⟨h2 m hm, h3 m hm⟩)⟩)
    (by
      intro k v ih
      simp only [wfKV, KV.key, KV.value, Bool.and_eq_true]
      constructor
      · rintro ⟨hk, hv⟩
        exact ⟨(JStr.wfB_iff k).1 hk, ih.1 hv⟩
      · rintro ⟨hk, hv⟩
        exact ⟨(JStr.wfB_iff k).2 hk, ih.2 hv⟩)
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
