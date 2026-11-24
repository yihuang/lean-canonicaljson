import LeanJson.FastProofLemmas

namespace LeanJson.Fast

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
    (hfuel : (escapeChars (r ++ l)).utf8Encode.size + 1 ≤ fuel) :
    strGo b fuel i start acc saw = some (String.ofList (e ++ r), i + 1) := by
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
  | cons c l ih =>
      sorry

end LeanJson.Fast
