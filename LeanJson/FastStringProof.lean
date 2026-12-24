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



theorem escape_body_decomp (e r l : List Char) (c : Char) :
    (escapeChars (e ++ r ++ c :: l)).utf8Encode =
      (escapeChars (e ++ r)).utf8Encode ++ (escapeChar c).utf8Encode ++
        (escapeChars l).utf8Encode := by
  rw [show e ++ r ++ c :: l = (e ++ r) ++ (c :: l) by simp [List.append_assoc]]
  rw [escapeChars_append']
  simp [escapeChars, List.utf8Encode_append, ByteArray.append_assoc]

theorem toUTF8_push_char {s : String} {c : Char} (h : c.utf8Size = 1) :
    s.toUTF8.push c.val.toUInt8 = (s.push c).toUTF8 := by
  rw [← ByteArray.append_toByteArray_singleton]
  show s.toByteArray ++ [c.val.toUInt8].toByteArray = (s.push c).toByteArray
  rw [String.toByteArray_push, List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton h]

theorem utf8Encode_size_pos_of_cons (d : Char) (ds : List Char) :
    0 < (d :: ds).utf8Encode.size := by
  rw [List.utf8Encode_cons, List.utf8Encode_singleton, ByteArray.size_append,
    List.size_toByteArray, String.length_utf8EncodeChar]
  have := Char.utf8Size_pos d
  omega

theorem escapeChar_utf8Encode_size_pos (c : Char) :
    0 < (escapeChar c).utf8Encode.size := by
  unfold escapeChar
  repeat' split
  all_goals exact utf8Encode_size_pos_of_cons _ _

theorem strGo_state_out (b pre : ByteArray) (tail : ByteArray) (e r : List Char) (i start : Nat)
    (acc : ByteArray) (saw : Bool)
    (hb : b = pre ++ (escapeChars (e ++ r)).utf8Encode ++ tail)
    (hraw : escapeChars r = r)
    (hsaw : saw = true ∨ e = [])
    (hacc : acc = (String.ofList e).toUTF8)
    (hstart : start = pre.size + (escapeChars e).utf8Encode.size)
    (hi : i = pre.size + (escapeChars (e ++ r)).utf8Encode.size) :
    (if saw then acc ++ b.extract start i else b.extract start i) =
      (String.ofList (e ++ r)).toUTF8 := by
  have hext : b.extract start i = (escapeChars r).utf8Encode := by
    have hb'' : b = ((pre ++ (escapeChars e).utf8Encode) ++
        (escapeChars r).utf8Encode) ++ tail := by
      rw [hb]
      rw [escapeChars_append']
      simp [ByteArray.append_assoc]
    have hstart2 : start = (pre ++ (escapeChars e).utf8Encode).size := by
      rw [hstart]; simp [ByteArray.size_append]
    have hi2 : i = (pre ++ (escapeChars e).utf8Encode).size +
        (escapeChars r).utf8Encode.size := by
      rw [hi]
      rw [escapeChars_append']
      simp [ByteArray.size_append, Nat.add_assoc]
    rw [hb'', hstart2, hi2]
    exact extract_mid _ _ _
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
    (hfuel : (escapeChars l).utf8Encode.size + 3 ≤ fuel) :
    strGo b fuel i start acc saw =
      some (String.ofList (e ++ r ++ l), i + (escapeChars l).utf8Encode.size + 1) := by
  induction l generalizing e r i start fuel acc saw b with
  | nil =>
      simp [escapeChars] at hfuel
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases fuel with
          | zero => omega
          | succ fuel =>
            rw [strGo.eq_2]
            dsimp only []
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
        have hfuelraw : (escapeChars l).utf8Encode.size + 3 ≤ fuel - bs.length := by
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
        have hfuel' : (escapeChars l).utf8Encode.size + 3 ≤ fuel - bs.length := hfuelraw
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
      · let bs := (escapeChar c).utf8Encode
        have hbE : b = (pre ++ (escapeChars (e ++ r)).utf8Encode) ++ bs ++
            ((escapeChars l).utf8Encode ++ (['"'].utf8Encode) ++ post) := by
          rw [hb]
          rw [escape_body_decomp e r l c]
          simp [bs, ByteArray.append_assoc]
        have hipre : i = (pre ++ (escapeChars (e ++ r)).utf8Encode).size := by
          rw [hi]; simp [ByteArray.size_append]
        have hstate : (if saw then acc ++ b.extract start i else b.extract start i) =
            (String.ofList (e ++ r)).toUTF8 :=
          strGo_state_out b pre (bs ++ ((escapeChars l).utf8Encode ++
            (['"'].utf8Encode) ++ post)) e r i start acc saw
            (by simpa [ByteArray.append_assoc] using hbE) hraw hsaw hacc hstart hi
        have hcsize : c.utf8Size = 1 := escapeChar_utf8Size_one_of_ne_singleton hrawc
        have hacc' : ((if saw then acc ++ b.extract start i else b.extract start i).push c.val.toUInt8) =
            (String.ofList (e ++ r ++ [c])).toUTF8 := by
          rw [hstate, toUTF8_push_char hcsize]
          congr 1
          rw [String.push_eq_append, String.singleton_eq_ofList,
            show e ++ r ++ [c] = (e ++ r) ++ [c] by rfl, String.ofList_append,
            String.ofList_append, String.ofList_append]
        have hfuel_eq : fuel = (fuel - 1) + 1 := by
          have : 1 ≤ fuel := by omega
          omega
        rw [hbE, hipre, hfuel_eq]
        rw [strGo_escape_any (pre ++ (escapeChars (e ++ r)).utf8Encode)
          ((escapeChars l).utf8Encode ++ (['"'].utf8Encode) ++ post) c start acc saw
          (fuel - 1) hrawc]
        rw [← hbE, ← hipre]
        have hstart' : i + bs.size =
            pre.size + (escapeChars (e ++ r ++ [c])).utf8Encode.size := by
          rw [hipre]
          rw [show e ++ r ++ [c] = (e ++ r) ++ c :: [] by simp [List.append_assoc]]
          rw [escape_body_decomp e r [] c]
          simp [bs, escapeChars, ByteArray.size_append, Nat.add_assoc]
        have hi' : i + bs.size =
            pre.size + (escapeChars ((e ++ r ++ [c]) ++ [])).utf8Encode.size := by
          simpa using hstart'
        have hcl : (escapeChars (c :: l)).utf8Encode.size =
            bs.size + (escapeChars l).utf8Encode.size := by
          simp [bs, escapeChars, List.utf8Encode_append, ByteArray.size_append]
        have hfuel' : (escapeChars l).utf8Encode.size + 3 ≤ fuel - 1 := by
          rw [hcl] at hfuel
          have hpos : 0 < bs.size := escapeChar_utf8Encode_size_pos c
          omega
        simpa [List.append_assoc, List.singleton_append, hcl, Nat.add_assoc] using
          ih b (e ++ r ++ [c]) [] (i + bs.size) (i + bs.size) (fuel - 1)
            ((if saw then acc ++ b.extract start i else b.extract start i).push c.val.toUInt8) true
            (by simpa [List.append_assoc, List.singleton_append] using hb)
            rfl (Or.inl rfl) hacc' hstart' hi' hfuel'


end LeanJson.Fast


namespace LeanJson.Fast

set_option maxHeartbeats 1000000 in
theorem strAt_render (s : String) (b pre post : ByteArray) (i fuel : Nat)
    (hb : b = pre ++ (renderBytes (.str s)) ++ post)
    (hi : i = pre.size)
    (hfuel : (escapeChars s.toList).utf8Encode.size + 3 ≤ fuel) :
    strAt b (fuel + 1) i = some (s, i + (renderBytes (.str s)).size) := by
  have hchars : (Json.str s).chars = encodeString s := by rw [Json.chars.eq_def]
  have hbytes : renderBytes (.str s) =
      (['"'].utf8Encode) ++ (escapeChars s.toList).utf8Encode ++ (['"'].utf8Encode) := by
    rw [renderBytes_eq, Json.renderBytes_eq_utf8Encode, hchars]
    change ('"' :: (escapeChars s.toList ++ ['"'])).utf8Encode = _
    rw [List.utf8Encode_cons, List.utf8Encode_append, ByteArray.append_assoc]
  rw [hbytes] at hb
  rw [strAt.eq_2]
  have hq : (['"'].utf8Encode) = ([0x22] : List UInt8).toByteArray := by decide
  have hbt : bt b i = 0x22 := by
    rw [hb, hi]
    simp only [ByteArray.append_assoc]
    rw [bt_prefixG]
    simp only [hq]
    exact bt_singleton2 0x22 ((escapeChars s.toList).utf8Encode ++
      ([0x22] : List UInt8).toByteArray ++ post)
  rw [show (bt b i == 0x22) = true by rw [hbt]; rfl]
  simp only [if_true]
  have hbaux : b = (pre ++ (['"'].utf8Encode)) ++
      (escapeChars ([] ++ [] ++ s.toList)).utf8Encode ++ (['"'].utf8Encode) ++ post := by
    rw [hb]
    simp [List.append_assoc, ByteArray.append_assoc]
  have hqsz : (['"'].utf8Encode).size = 1 := by decide
  have hi' : i + 1 = (pre ++ (['"'].utf8Encode)).size +
      (escapeChars ([] ++ [])).utf8Encode.size := by
    rw [hi]
    simp [ByteArray.size_append, hqsz, escapeChars]
  have hstart' : i + 1 = (pre ++ (['"'].utf8Encode)).size +
      (escapeChars []).utf8Encode.size := by
    rw [hi]
    simp [ByteArray.size_append, hqsz, escapeChars]
  have hres := strGo_render_aux b (pre ++ (['"'].utf8Encode)) post [] [] s.toList
    (i + 1) (i + 1) fuel .empty false hbaux rfl (Or.inr rfl)
    (by simp [String.toUTF8_ofList']) hstart' hi' hfuel
  rw [hres]
  congr 1
  rw [hbytes]
  simp [ByteArray.size_append, Nat.add_assoc, hqsz]

end LeanJson.Fast

