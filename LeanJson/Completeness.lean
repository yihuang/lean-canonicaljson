import LeanJson.Proofs

set_option linter.unusedSimpArgs false

namespace LeanJson

def P1 (j : Json) : Prop :=
  j.WF → ∀ (fuel : Nat) (rest : List Char), fuel ≥ j.fuel → Ctx rest →
    parseValue fuel (j.chars ++ rest) = some (j, rest)

def P2 (m : KV) : Prop :=
  (KV.value m).WF → ∀ (fuel : Nat) (rest : List Char), fuel ≥ (KV.value m).fuel → Ctx rest →
    parseValue fuel ((KV.value m).chars ++ rest) = some (KV.value m, rest)

def P3 (xs : List Json) : Prop :=
  (∀ x ∈ xs, x.WF) → ∀ (fuel : Nat) (rest : List Char), fuel ≥ elemsFuel xs → Ctx rest →
    parseElems fuel (elemsChars xs ++ ']' :: rest) = some (xs, rest)

def P4 (kvs : List KV) : Prop :=
  ((kvs.map KV.key).Nodup ∧ ∀ m ∈ kvs, (KV.value m).WF) →
    ∀ (fuel : Nat) (rest : List Char), fuel ≥ membersFuel kvs → Ctx rest →
      parseMembers fuel (membersChars kvs ++ '}' :: rest) = some (kvs, rest)

theorem parseValue_complete : ∀ j : Json, P1 j :=
  Json.rec (motive_1 := P1) (motive_2 := P2) (motive_3 := P3) (motive_4 := P4)
    (by
      intro _ fuel rest hfuel hctx
      cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f => simp [parseValue, Json.chars])
    (by
      intro b hWF fuel rest hfuel hctx
      cases b <;> cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f => simp [parseValue, Json.chars])
    (by
      intro n hWF fuel rest hfuel hctx
      cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f => simpa only [Json.chars] using parseValue_num n f rest hctx.numStop)
    (by
      intro s hWF fuel rest hfuel hctx
      cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f =>
          simp only [Json.chars, encodeString, List.cons_append, List.append_assoc,
            List.singleton_append, List.nil_append]
          rw [Nat.add_one]
          rw [parseValue.eq_8 f (escapeChars s.toList ++ '"' :: rest)]
          have hs : parseString ('"' :: (escapeChars s.toList ++ '"' :: rest)) = some (s, rest) := by
            simpa [encodeString, List.cons_append, List.singleton_append, List.append_assoc]
              using parseString_encodeString s rest
          rw [hs])
    (by
      intro xs ih hWF fuel rest hfuel hctx
      cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f =>
          have hfuel' : f + 1 ≥ elemsFuel xs + 1 := by simpa [Json.fuel] using hfuel
          have hwfx : ∀ x ∈ xs, x.WF := by simpa [Json.WF] using hWF
          have hf : f ≥ elemsFuel xs := by omega
          have he := ih hwfx f rest hf hctx
          simp only [Json.chars, List.singleton_append, List.append_assoc]
          rw [Nat.add_one]
          simp only [List.append_assoc, List.cons_append]
          rw [parseValue.eq_6 f (elemsChars xs ++ ']' :: rest)]
          rw [he])
    (by
      intro kvs ih hWF fuel rest hfuel hctx
      cases fuel with
      | zero => simp [Json.fuel] at hfuel
      | succ f =>
          have hfuel' : f + 1 ≥ membersFuel kvs + 1 := by simpa [Json.fuel] using hfuel
          have hwf : ((kvs.map KV.key).Nodup ∧ ∀ m ∈ kvs, (KV.value m).WF) := by
            simpa [Json.WF] using hWF
          have hf : f ≥ membersFuel kvs := by omega
          have he := ih hwf f rest hf hctx
          simp only [Json.chars, List.singleton_append, List.append_assoc]
          rw [Nat.add_one]
          simp only [List.append_assoc, List.cons_append]
          rw [parseValue.eq_7 f (membersChars kvs ++ '}' :: rest)]
          rw [he]
          simp [checkObj, hwf.1])
    (by
      intro k v ih hv
      exact ih hv)
    (by
      intro hAll fuel rest hfuel hctx
      cases fuel with
      | zero => simp [elemsFuel] at hfuel
      | succ f => simp [parseElems, elemsChars])
    (by
      intro head tail ihHead ihTail hAll fuel rest hfuel hctx
      have hh : head.WF := hAll head (by simp)
      have ht : ∀ x ∈ tail, x.WF := fun x hx => hAll x (by simp [hx])
      cases fuel with
      | zero => simp [elemsFuel] at hfuel
      | succ f =>
          have hfuel' : f + 1 ≥ max (Json.fuel head) (elemsFuel tail) + 2 := by
            simpa [elemsFuel] using hfuel
          have hfl : f ≥ Json.fuel head := by omega
          have hft : f ≥ elemsFuel tail := by omega
          have hctxNil : Ctx (']' :: rest) := by unfold Ctx; exact Or.inr (Or.inl rfl)
          have hctxComma : Ctx (',' :: (elemsChars tail ++ ']' :: rest)) := by
            unfold Ctx; exact Or.inl rfl
          have hheadNil := ihHead hh f (']' :: rest) hfl hctxNil
          have hheadCons := ihHead hh f (',' :: (elemsChars tail ++ ']' :: rest)) hfl hctxComma
          cases tail with
          | nil =>
              rw [elemsChars.eq_2]
              rw [Nat.add_one]
              rw [parseElems.eq_3 (Json.chars head ++ ']' :: rest) f
                (fun r hr => Json.chars_cons_ne_bracket head (']' :: rest) r hr)]
              rw [hheadNil]
              simp
          | cons y ys =>
              rw [elemsChars.eq_3]
              rw [Nat.add_one]
              rw [show head.chars ++ ',' :: elemsChars (y :: ys) ++ ']' :: rest =
                  head.chars ++ ',' :: (elemsChars (y :: ys) ++ ']' :: rest) by simp]
              rw [parseElems.eq_3
                (Json.chars head ++ ',' :: (elemsChars (y :: ys) ++ ']' :: rest)) f
                (fun r hr => Json.chars_cons_ne_bracket head
                  (',' :: (elemsChars (y :: ys) ++ ']' :: rest)) r hr)]
              rw [hheadCons]
              simp
              have ht' : ∀ x ∈ y :: ys, x.WF := ht
              have hy := ihTail ht' f rest hft hctx
              rw [hy]
              split
              · rename_i t heq
                exact absurd heq (elemsChars_cons_ne_bracket y ys rest t)
              · simp)
    (by
      intro hWF fuel rest hfuel hctx
      cases fuel with
      | zero => simp [membersFuel] at hfuel
      | succ f => simp [parseMembers, membersChars])
    (by
      intro head tail ihHead ihTail hWF fuel rest hfuel hctx
      rcases head with ⟨k, v⟩
      have hv : v.WF := hWF.2 (.mk k v) (by simp)
      have htail : ((tail.map KV.key).Nodup ∧ ∀ m ∈ tail, (KV.value m).WF) := by
        constructor
        · exact hWF.1.of_cons
        · intro m hm
          exact hWF.2 m (by simp [hm])
      cases fuel with
      | zero => simp [membersFuel] at hfuel
      | succ f =>
          have hfuel' : f + 1 ≥ max (Json.fuel v) (membersFuel tail) + 2 := by
            simpa [membersFuel] using hfuel
          have hfv : f ≥ v.fuel := by omega
          have hft : f ≥ membersFuel tail := by omega
          have hctxBrace : Ctx ('}' :: rest) := by unfold Ctx; exact Or.inr (Or.inr rfl)
          have hctxComma : Ctx (',' :: (membersChars tail ++ '}' :: rest)) := by
            unfold Ctx; exact Or.inl rfl
          have hheadBrace := ihHead hv f ('}' :: rest) hfv hctxBrace
          have hheadComma := ihHead hv f (',' :: (membersChars tail ++ '}' :: rest)) hfv hctxComma
          cases tail with
          | nil =>
              rw [membersChars.eq_2]
              rw [Nat.add_one]
              rw [parseMembers.eq_3 (KV.chars (.mk k v) ++ '}' :: rest) f
                (fun r hr => membersChars_cons_ne_brace (.mk k v) [] rest r (by
                  simpa [membersChars.eq_2] using hr))]
              simp only [KV.chars, List.cons_append]
              have hstr : parseString (encodeString k ++ ':' :: v.chars ++ '}' :: rest) =
                  some (k, ':' :: (v.chars ++ '}' :: rest)) := by
                simpa [encodeString, List.cons_append, List.singleton_append, List.append_assoc,
                  List.nil_append] using parseString_encodeString k (':' :: (v.chars ++ '}' :: rest))
              rw [hstr]
              simp
              have hheadBrace' : parseValue f (v.chars ++ '}' :: rest) = some (v, '}' :: rest) := by
                simpa [KV.value] using hheadBrace
              rw [hheadBrace']
              simp
          | cons m ms =>
              rw [membersChars.eq_3]
              rw [Nat.add_one]
              rw [show KV.chars (.mk k v) ++ ',' :: membersChars (m :: ms) ++ '}' :: rest =
                  KV.chars (.mk k v) ++ ',' :: (membersChars (m :: ms) ++ '}' :: rest) by simp]
              rw [parseMembers.eq_3
                (KV.chars (.mk k v) ++ ',' :: (membersChars (m :: ms) ++ '}' :: rest)) f
                (fun r hr => membersChars_cons_ne_brace (.mk k v) (m :: ms) rest r (by
                  simpa [membersChars.eq_3] using hr))]
              simp only [KV.chars, List.cons_append]
              have hstr : parseString (encodeString k ++ ':' :: v.chars ++ ',' ::
                  (membersChars (m :: ms) ++ '}' :: rest)) =
                  some (k, ':' :: (v.chars ++ ',' :: (membersChars (m :: ms) ++ '}' :: rest))) := by
                simpa [encodeString, List.cons_append, List.singleton_append, List.append_assoc,
                  List.nil_append] using parseString_encodeString k (':' :: (v.chars ++ ',' ::
                    (membersChars (m :: ms) ++ '}' :: rest)))
              rw [hstr]
              simp
              have hheadComma' : parseValue f (v.chars ++ ',' :: (membersChars (m :: ms) ++ '}' :: rest)) =
                  some (v, ',' :: (membersChars (m :: ms) ++ '}' :: rest)) := by
                simpa [KV.value] using hheadComma
              rw [hheadComma']
              simp
              have hm := ihTail htail f rest hft hctx
              rw [hm]
              split
              · rename_i t heq
                exact absurd heq (membersChars_cons_ne_brace m ms rest t)
              · simp)

end LeanJson
