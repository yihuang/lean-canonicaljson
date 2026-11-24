import LeanJson.FastProofLemmas

namespace LeanJson.Fast

theorem escapeChars_raw_cons (c : Char) (l : List Char) (h : escapeChar c = [c]) :
    escapeChars (c :: l) = c :: escapeChars l := by
  simp [escapeChars, h]

theorem raw_body_decomp (e r l : List Char) (c : Char)
    (hraw : escapeChars r = r) (hrawc : escapeChar c = [c]) :
    (escapeChars (e ++ r ++ c :: l)).utf8Encode =
      (escapeChars (e ++ r)).utf8Encode ++ (String.utf8EncodeChar c).toByteArray ++
        (escapeChars l).utf8Encode := by
  rw [show e ++ r ++ c :: l = (e ++ r) ++ (c :: l) by simp [List.append_assoc]]
  rw [escapeChars_append', escapeChars_raw_cons c l hrawc, List.utf8Encode_append,
    List.utf8Encode_cons, List.utf8Encode_singleton]
  rw [ByteArray.append_assoc]

theorem raw_size_decomp (r l : List Char) (c : Char)
    (hraw : escapeChars r = r) (hrawc : escapeChar c = [c]) :
    (escapeChars (r ++ c :: l)).utf8Encode.size =
      (escapeChars r).utf8Encode.size + (String.utf8EncodeChar c).length +
        (escapeChars l).utf8Encode.size := by
  have h := raw_body_decomp [] r l c hraw hrawc
  simp only [List.nil_append] at h
  rw [h]
  rw [ByteArray.size_append, ByteArray.size_append, List.size_toByteArray, Nat.add_assoc]


set_option maxHeartbeats 1000000 in
theorem strGo_render_aux
    (b pre post : ByteArray) (e r l : List Char) (i start fuel : Nat)
    (acc : ByteArray) (saw : Bool)
    (hb : b = pre ++ (escapeChars (e ++ r ++ l)).utf8Encode ++ (['"'].utf8Encode) ++ post)
    (hraw : escapeChars r = r)
    (hsaw : saw = true ∨ e = [])
    (hacc : acc = (String.ofList e).toUTF8)
    (hstart : start = pre.size + (escapeChars e).utf8Encode.size)
    (hi : i = pre.size + (escapeChars (e ++ r)).utf8Encode.size)
    (hfuel : (escapeChars l).utf8Encode.size + 1 ≤ fuel) :
    strGo b fuel i start acc saw =
      some (String.ofList (e ++ r ++ l), i + (escapeChars l).utf8Encode.size + 1) := by
  induction l generalizing e r i start fuel acc saw b with
  | nil =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          rw [strGo.eq_2]
          have hb' : b = (pre ++ (escapeChars (e ++ r)).utf8Encode) ++ (['"'].utf8Encode) ++ post := by
            rw [hb]
            simp [escapeChars_append']
          have hi' : i = (pre ++ (escapeChars (e ++ r)).utf8Encode).size := by
            rw [hi]; simp [ByteArray.size_append]
          have hbt : bt b i = 0x22 := by
            rw [hb', hi']
            rw [ByteArray.append_assoc]
            rw [bt_prefixG]
            rw [show (['"'].utf8Encode) = ([0x22] : List UInt8).toByteArray by decide]
            exact bt_singleton2 0x22 post
          have hext : b.extract start i = (escapeChars r).utf8Encode := by
            have hb'' : b = ((pre ++ (escapeChars e).utf8Encode) ++
                (escapeChars r).utf8Encode) ++ ((['"'].utf8Encode) ++ post) := by
              rw [hb']
              rw [escapeChars_append']
              simp [ByteArray.append_assoc]
            have hstart2 : start = (pre ++ (escapeChars e).utf8Encode).size := by
              rw [hstart]; simp [ByteArray.size_append]
            have hi2 : i = (pre ++ (escapeChars e).utf8Encode).size +
                (escapeChars r).utf8Encode.size := by
              rw [hi']
              rw [escapeChars_append']
              simp [ByteArray.size_append, Nat.add_assoc]
            rw [hb'', hstart2, hi2]
            exact extract_mid _ _ _
          have hout : (if saw then acc ++ b.extract start i else b.extract start i) =
              (String.ofList (e ++ r)).toUTF8 := by
            rcases hsaw with hs | he
            · subst saw
              rw [if_pos rfl, hacc, String.toUTF8_ofList', hext, hraw,
                ← List.utf8Encode_append, String.toUTF8_ofList']
            · subst e
              have hacc0 : acc = ByteArray.empty := by simpa [String.toUTF8_ofList'] using hacc
              have hstart0 : start = pre.size := by simpa [escapeChars] using hstart
              have hext0 : b.extract start i = (escapeChars r).utf8Encode := by
                simpa [hstart0] using hext
              cases saw with
              | false =>
                  simp only [Bool.false_eq_true, if_false]
                  simp [hext0, hraw, String.toUTF8_ofList']
              | true =>
                  simp only [if_true]
                  simp [hacc0, hext0, hraw, String.toUTF8_ofList']
          rw [show (bt b i == 0x22) = true by rw [hbt]; rfl]
          simp only [if_true, hout]
          rw [String.toUTF8_ofList', String.fromUTF8?_utf8Encode_ofList]
          simp [escapeChars]
  | cons c l ih =>
      by_cases hrawc : escapeChar c = [c]
      · obtain ⟨hcq, hcb, hc20⟩ := escapeChar_eq_singleton_imp hrawc
        let bs := String.utf8EncodeChar c
        have hbs : ∀ x ∈ bs, x ≠ 0x22 ∧ x ≠ 0x5C ∧ ¬ x < 0x20 := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          exact utf8EncodeChar_byte_raw hc20 hcq hcb hk
        have hfuelraw : (escapeChars l).utf8Encode.size + 1 ≤ fuel - bs.length := by
          have hh := hfuel
          rw [show escapeChars (c :: l) = c :: escapeChars l by simp [escapeChars, hrawc]] at hh
          rw [utf8Encode_cons_size] at hh
          simp [bs, String.length_utf8EncodeChar] at hh ⊢
          omega
        have hbraw : b = (pre ++ (escapeChars (e ++ r)).utf8Encode) ++ bs.toByteArray ++
            ((escapeChars l).utf8Encode ++ (['"'].utf8Encode) ++ post) := by
          rw [hb]
          rw [raw_body_decomp e r l c hraw hrawc]
          simp [bs, ByteArray.append_assoc]
        have hipre : i = (pre ++ (escapeChars (e ++ r)).utf8Encode).size := by
          rw [hi]; simp [ByteArray.size_append]
        have hfuelle : fuel = (fuel - bs.length) + bs.length := by
          have : bs.length ≤ fuel := by omega
          omega
        have hraw' : escapeChars (r ++ [c]) = r ++ [c] := by
          rw [escapeChars_append', hraw]
          simp [escapeChars, hrawc]
        have hi' : (pre ++ (escapeChars (e ++ r)).utf8Encode).size + bs.length =
            pre.size + (escapeChars (e ++ (r ++ [c]))).utf8Encode.size := by
          rw [show e ++ (r ++ [c]) = (e ++ r) ++ c :: [] by simp [List.append_assoc]]
          rw [raw_body_decomp e r [] c hraw hrawc]
          simp [bs, escapeChars, ByteArray.size_append, Nat.add_assoc]
        have hfuel' : (escapeChars l).utf8Encode.size + 1 ≤ fuel - bs.length := hfuelraw
        rw [hbraw, hipre, hfuelle]
        rw [strGo_bytes (pre ++ (escapeChars (e ++ r)).utf8Encode)
          ((escapeChars l).utf8Encode ++ (['"'].utf8Encode) ++ post) bs start acc saw
          (fuel - bs.length) hbs]
        have hcl : (escapeChars (c :: l)).utf8Encode.size =
            bs.length + (escapeChars l).utf8Encode.size := by
          rw [show escapeChars (c :: l) = c :: escapeChars l by simp [escapeChars, hrawc],
            utf8Encode_cons_size]
          simp [bs, String.length_utf8EncodeChar]
        simpa [hbraw, hcl, Nat.add_assoc] using ih b e (r ++ [c]) ((pre ++ (escapeChars (e ++ r)).utf8Encode).size + bs.length)
          start (fuel - bs.length) acc saw
          (by simpa [List.append_assoc, List.singleton_append] using hb)
          hraw' hsaw hacc hstart hi' hfuel'
      · sorry

end LeanJson.Fast
