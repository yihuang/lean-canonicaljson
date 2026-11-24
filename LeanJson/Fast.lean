/-
  A byte-level scanner and printer for canonical JSON.

  `Json.chars`/`parse` (the verified core) work on `List Char`; that is the right
  level for the specification and its proofs, but it allocates one cons cell per
  character.  This module is the execution engine: it prints into a single
  `String` with `String.push` (amortised in-place growth) and parses with a
  `ByteArray` cursor, never materialising `List Char`.

  Trust boundary: `render` is proved equal to `Json.render` (`render_eq`), and
  `parseChecked` re-checks its scanner against that rendering plus the verified
  `wfB`, so its soundness is a theorem even though the scanner itself is not
  verified.  `parse` is `parseChecked` followed by the verified reference parser
  when the fast path declines; that fallback is what makes `parse_complete`
  unconditional.  Scanner completeness (acceptance of every canonical text) is
  exercised by differential tests against the reference parser: the
  `agreeCanonical` guards here and the `fastu` mode of `test/fuzz.py`.

  On a 120 KB canonical document (2000 objects) the print path is ~7x,
  `parse` ~3.5x, and the unchecked scanner ~6x faster than the `List Char`
  reference (`lake build bench`).  Numbers use `Nat.repr` and string slices
  rather than `NatLit` lists, and the scanner validates UTF-8 as it decodes
  strings instead of making a separate whole-document pass.

  Proved here:

  * `render_eq` — the fast printer is `Json.render`;
  * `numRender_eq` — the fast number printer is `Num.render`;
  * `parse_iff`/`parseString_iff` — the accepted language is exactly the
    canonical renderings of `WF` values (`parse_sound` + `parse_complete`);
  * `parseChecked_sound` — the fallback-free path is sound;
  * `scan_render` — the complete `scan` never rejects a canonical rendering
    (a corollary of `parse_complete`);
  * `parseChecked_render_of_scanFast` — conditional on the raw scan accepting,
    the fallback-free path is complete;
  * `bt_append_left`/`bt_append_right`, `String.fromUTF8?_toUTF8`,
    `renderBytes_valid` — the byte-level facts the remaining proof needs.

  `scan` is complete by construction: it uses `scanFast` when the result passes
  `canonicalB`, and the verified reference parser otherwise.  `parseUnchecked`
  exposes the raw `scanFast` engine for callers that accept its input language
  on trust.

  Remaining sharpening: `scanFast_render (h : j.WF) :
  scanFast (renderBytes j) = some j`, i.e. the raw engine never rejects
  canonical input.  This is the only missing lemma: it discharges the
  hypothesis of `parseChecked_render_of_scanFast`, after which the fallback in
  `parse` (and the second, `List Char` parse it can cost on rejected input) can
  be deleted without changing any statement.  `parseChecked` already exposes
  the fallback-free behaviour for callers who prefer not to pay that
  insurance.  The proof is a cursor induction over the renderer's chunks:
  string bodies (`strGo` vs `escapeChar`, using `String.fromUTF8?_toUTF8`),
  numbers (`NatLit` digits vs the `Nat` accumulator, needing `NatLit`
  injectivity and a `take`/`drop` digit split), and the structural loop
  (`arrGo`/`objGo`), all driven by `bt_append_*`.  Ingredients already located:
  `List.utf8Encode_append`/`utf8Encode_cons` and `String.toByteArray_append`
  split the rendering into per-character chunks;
  `UInt8.isUTF8FirstByte_getElem_utf8EncodeChar` (with
  `Char.utf8Size_eq_one_iff` and the `isUTF8ContinuationByte_*` lemmas) shows
  that only a character's first byte can be `0x22`/`0x5C`/a C0 control, so a
  raw run ends only at a real token; `Nat.toDigits_eq_ite` gives the digit fold
  for `digitsGo` and `Nat.div_add_mod` the `frac` recomposition.  The fuel bound
  needs a per-index invariant such as `2 * (b.size - i) + 16`, because
  `scanFuel` is a global bound while the loops thread fuel level by level.
-/
import LeanJson.Bytes

namespace LeanJson

/-! ## Fast number rendering -/

/-- `Digit.toChar` is `Nat.digitChar` for canonical decimal digits. -/
theorem Digit.toChar_eq_digitChar (d : Digit) :
    d.toChar = Nat.digitChar d.toNat := by
  apply Char.toNat_inj.mp
  have h := Digit.toChar_toNat d
  have h2 := Nat.toNat_digitChar_of_lt_ten (n := d.toNat) d.val.isLt
  rw [h, h2]
  rfl

/-- The leading character of a non-zero literal is its decimal digit. -/
theorem NatLit.firstChar_eq_digitChar (first : Fin 9) :
    NatLit.firstChar first = Nat.digitChar (first.val + 1) := by
  unfold NatLit.firstChar
  rw [Digit.toChar_eq_digitChar]
  simp [Digit.toNat]

namespace NatLit

/-- Appending a digit appends its character. -/
theorem chars_snocDigit (l : NatLit) (hl : l ≠ .zero) (d : Digit) :
    (snocDigit l d).chars = l.chars ++ [d.toChar] := by
  cases l with
  | zero => exact absurd rfl hl
  | nonzero first rest =>
      simp [snocDigit, chars, digitChars, List.map_append]

/-- The characters of `ofNatAux n` are the decimal digits of `n`. -/
theorem chars_ofNatAux (n : Nat) (h : n ≠ 0) :
    (ofNatAux n h).chars = Nat.toDigits 10 n := by
  induction n, h using ofNatAux.induct with
  | case1 n h hlt =>
      rw [ofNatAux.eq_1, dite_eq_left hlt, Nat.toDigits_of_lt_base hlt]
      simp only [chars, digitChars, List.map_nil]
      rw [firstChar_eq_digitChar]
      have hn : 0 < n := Nat.pos_of_ne_zero h
      rw [show n - 1 + 1 = n by omega]
  | case2 n h hge ih =>
      rw [ofNatAux.eq_1, dite_eq_right hge]
      have hdiv : n / 10 ≠ 0 := by
        have : 0 < n / 10 := Nat.div_pos (by omega) (by decide)
        omega
      have hne := (ofNatAux_spec (n / 10) hdiv).2
      rw [chars_snocDigit (ofNatAux (n / 10) hdiv) hne]
      rw [ih]
      have hto : Nat.toDigits 10 n =
          Nat.toDigits 10 (n / 10) ++ [Nat.digitChar (n % 10)] := by
        rw [Nat.toDigits_eq_ite (b := 10) (n := n) (by decide), ite_eq_right (by omega)]
      rw [hto, Digit.toChar_eq_digitChar]
      simp [Digit.toNat]

/-- The characters of `ofNat n` are the decimal digits of `n`. -/
theorem chars_ofNat (n : Nat) : (ofNat n).chars = Nat.toDigits 10 n := by
  by_cases h : n = 0
  · simp [ofNat, h, chars, Nat.toDigits_zero]
  · simp [ofNat, h, chars_ofNatAux n h]

/-- The literal renderer agrees with the runtime's decimal conversion. -/
theorem render_ofNat (n : Nat) : String.ofList (ofNat n).chars = Nat.repr n := by
  rw [chars_ofNat, Nat.repr_eq_ofList_toDigits]

end NatLit

namespace Fast

/-- Insert the decimal point `k` digits from the right, using string slices. -/
def decMagRender (n k : Nat) : String :=
  let s := Nat.repr n
  if k < s.length then
    (s.take (s.length - k)).copy ++ "." ++ (s.drop (s.length - k)).copy
  else
    "0." ++ String.ofList (List.replicate (k - s.length) '0') ++ s

theorem decMagRender_eq (n k : Nat) :
    decMagRender n k = String.ofList (Num.decMagChars n k) := by
  unfold decMagRender
  apply String.toList_inj.mp
  rw [← NatLit.render_ofNat (n := n)]
  unfold Num.decMagChars Num.decDigitChars
  simp only [NatLit.digitList_chars (NatLit.ofNat n), String.toList_ofList,
    String.length_ofList, List.map_take, List.map_drop]
  have hlen : (NatLit.ofNat n).digitList.length = (NatLit.ofNat n).chars.length := by
    simpa using congrArg List.length (NatLit.digitList_chars (NatLit.ofNat n))
  rw [hlen]
  split <;> simp

/-- Number rendering without `List Char` or `NatLit`: `Nat.repr` and slices. -/
def numRender (n : Num) : String :=
  match n with
  | .int i => (if i < 0 then "-" else "") ++ Nat.repr i.natAbs
  | .dec m k => (if m < 0 then "-" else "") ++ decMagRender m.natAbs k

/-- The fast number renderer produces canonical bytes. -/
theorem numRender_eq (n : Num) : numRender n = n.render := by
  unfold numRender Num.render
  cases n with
  | int i =>
      simp only [Num.chars, Num.intChars]
      split <;> simp [NatLit.render_ofNat]
  | dec m k =>
      simp only [Num.chars, Num.signChars, String.ofList_append]
      rw [decMagRender_eq]
      by_cases hm : m < 0 <;> simp [hm]
      all_goals (split <;> simp [String.append_assoc])


/-! ## Printing -/

/-- Push the canonical escape of `c`.  Mirrors `escapeChar` character by
character, but appends directly to the accumulator. -/
def escChar (acc : String) (c : Char) : String :=
  if c = '"' then (acc.push '\\').push '"'
  else if c = '\\' then (acc.push '\\').push '\\'
  else if c = '\x08' then (acc.push '\\').push 'b'
  else if c = '\x09' then (acc.push '\\').push 't'
  else if c = '\x0A' then (acc.push '\\').push 'n'
  else if c = '\x0C' then (acc.push '\\').push 'f'
  else if c = '\x0D' then (acc.push '\\').push 'r'
  else if c.toNat < 0x20 then
    (((((acc.push '\\').push 'u').push '0').push '0').push
      (hexDigit (c.toNat / 16 % 16))).push (hexDigit (c.toNat % 16))
  else acc.push c

theorem null_eq : ("null" : String) = String.ofList ['n', 'u', 'l', 'l'] := rfl

theorem true_eq : ("true" : String) = String.ofList ['t', 'r', 'u', 'e'] := rfl

theorem false_eq : ("false" : String) = String.ofList ['f', 'a', 'l', 's', 'e'] := rfl

/-- A push-loop is an append of the encoded characters. -/
theorem push_list (s : String) (l : List Char) :
    l.foldl (fun a c => a.push c) s = s ++ String.ofList l := by
  induction l generalizing s with
  | nil => rw [List.foldl_nil, String.ofList_nil, String.append_empty]
  | cons c cs ih =>
      rw [List.foldl_cons, ih, String.push_eq_append, String.singleton_eq_ofList,
        String.append_assoc, ← String.ofList_append]
      simp

/-- One character's escape, in accumulator form. -/
theorem escChar_eq (acc : String) (c : Char) :
    escChar acc c = acc ++ String.ofList (escapeChar c) := by
  unfold escChar escapeChar
  repeat' split
  all_goals (rw [← push_list]; rfl)

/-- Append the escaped contents of `s` (no surrounding quotes). -/
def escInto (acc s : String) : String := s.foldl escChar acc

theorem foldl_escChar (acc : String) (l : List Char) :
    l.foldl escChar acc = acc ++ String.ofList (escapeChars l) := by
  induction l generalizing acc with
  | nil => rw [List.foldl_nil, escapeChars, String.ofList_nil, String.append_empty]
  | cons c cs ih =>
      rw [List.foldl_cons, ih, escChar_eq, escapeChars, String.ofList_append,
        String.append_assoc]

theorem escInto_eq (acc s : String) :
    escInto acc s = acc ++ String.ofList (escapeChars s.toList) := by
  unfold escInto
  rw [String.foldl_eq_foldl_toList, foldl_escChar]

mutual
  /-- Append the rendering of `j` to the builder `acc`. -/
  def into (acc : String) : Json → String
    | .null => acc ++ "null"
    | .bool true => acc ++ "true"
    | .bool false => acc ++ "false"
    | .num n => acc ++ numRender n
    | .str s => (escInto (acc.push '"') s).push '"'
    | .arr xs => elems (acc.push '[') xs
    | .obj kvs => members (acc.push '{') kvs

  def elems (acc : String) : List Json → String
    | [] => acc.push ']'
    | [x] => (into acc x).push ']'
    | x :: y :: rest => elems ((into acc x).push ',') (y :: rest)

  def members (acc : String) : List KV → String
    | [] => acc.push '}'
    | [m] => (kvInto acc m).push '}'
    | m :: n :: rest => members ((kvInto acc m).push ',') (n :: rest)

  def kvInto (acc : String) : KV → String
    | .mk k v => into ((escInto (acc.push '"') k).push '"' |>.push ':') v
end

/-- Canonical rendering, built in place. -/
def render (j : Json) : String := into "" j

/-- Canonical rendering as UTF-8 bytes. -/
def renderBytes (j : Json) : ByteArray := (render j).toUTF8

theorem toList_null : ("null" : String).toList = ['n', 'u', 'l', 'l'] := by
  rw [null_eq, String.toList_ofList]

theorem toList_true : ("true" : String).toList = ['t', 'r', 'u', 'e'] := by
  rw [true_eq, String.toList_ofList]

theorem toList_false : ("false" : String).toList = ['f', 'a', 'l', 's', 'e'] := by
  rw [false_eq, String.toList_ofList]

theorem push_list_toList (s : String) (l : List Char) :
    (l.foldl (fun a c => a.push c) s).toList = s.toList ++ l := by
  induction l generalizing s with
  | nil => simp
  | cons c cs ih =>
      rw [List.foldl_cons, ih, String.toList_push]
      simp [List.append_assoc]

theorem escChar_toList (acc : String) (c : Char) :
    (escChar acc c).toList = acc.toList ++ escapeChar c := by
  unfold escChar escapeChar
  repeat' split
  all_goals (rw [← push_list_toList]; rfl)

theorem foldl_escChar_toList (acc : String) (l : List Char) :
    (l.foldl escChar acc).toList = acc.toList ++ escapeChars l := by
  induction l generalizing acc with
  | nil => simp [escapeChars]
  | cons c cs ih =>
      rw [List.foldl_cons, ih, escChar_toList, escapeChars, List.append_assoc]

theorem escInto_toList (acc s : String) :
    (escInto acc s).toList = acc.toList ++ escapeChars s.toList := by
  unfold escInto
  rw [String.foldl_eq_foldl_toList, foldl_escChar_toList]

mutual
  theorem into_eq (acc : String) (j : Json) :
      (into acc j).toList = acc.toList ++ j.chars := by
    cases j with
    | null => rw [into, Json.chars, String.toList_append, toList_null]
    | bool b =>
        cases b with
        | true => rw [into, Json.chars, String.toList_append, toList_true]
        | false => rw [into, Json.chars, String.toList_append, toList_false]
    | num n =>
        rw [into, Json.chars, String.toList_append, numRender_eq, Num.render,
          String.toList_ofList]
    | str s =>
        rw [into, Json.chars, encodeString]
        simp only [String.toList_push]
        rw [escInto_toList]
        simp [String.toList_push]
    | arr xs =>
        rw [into, Json.chars, elems_eq]
        simp [String.toList_push]
    | obj kvs =>
        rw [into, Json.chars, members_eq]
        simp [String.toList_push]

  theorem elems_eq (acc : String) (xs : List Json) :
      (elems acc xs).toList = acc.toList ++ (elemsChars xs ++ [']']) := by
    match xs with
    | [] =>
        rw [elems, elemsChars, List.nil_append, String.toList_push]
    | [x] =>
        rw [elems, elemsChars]
        simp only [String.toList_push]
        rw [into_eq]
        simp
    | x :: y :: rest =>
        rw [elems, elemsChars, elems_eq]
        simp only [String.toList_push]
        rw [into_eq]
        simp

  theorem members_eq (acc : String) (ms : List KV) :
      (members acc ms).toList = acc.toList ++ (membersChars ms ++ ['}']) := by
    match ms with
    | [] =>
        rw [members, membersChars, List.nil_append, String.toList_push]
    | [m] =>
        rw [members, membersChars]
        simp only [String.toList_push]
        rw [kvInto_eq]
        simp
    | m :: n :: rest =>
        rw [members, membersChars, members_eq]
        simp only [String.toList_push]
        rw [kvInto_eq]
        simp

  theorem kvInto_eq (acc : String) (m : KV) :
      (kvInto acc m).toList = acc.toList ++ KV.chars m := by
    cases m with
    | mk k v =>
        rw [kvInto, KV.chars, encodeString, into_eq]
        simp only [String.toList_push]
        rw [escInto_toList]
        simp [String.toList_push]
end
theorem render_eq (j : Json) : render j = j.render := by
  rw [← String.toList_inj, render, Json.render, into_eq, String.toList_empty,
    String.toList_ofList, List.nil_append]

theorem renderBytes_eq (j : Json) : renderBytes j = Json.renderBytes j := by
  rw [renderBytes, render_eq]
  rfl

/-- The printer only emits UTF-8, so its output always validates. -/
theorem renderBytes_valid (j : Json) : (renderBytes j).validateUTF8 = true := by
  rw [renderBytes_eq, Json.renderBytes_eq_utf8Encode, ByteArray.validateUTF8_eq_true_iff]
  exact .intro j.chars rfl


/-! ## Scanning -/

/-- Byte at `i`, or `0xFF` past the end.  `0xFF` never occurs in valid UTF-8,
so it doubles as an end-of-input marker. -/
@[inline] def bt (b : ByteArray) (i : Nat) : UInt8 :=
  if h : i < b.size then b[i] else 0xFF

theorem bt_of_lt {b : ByteArray} {i : Nat} (h : i < b.size) : bt b i = b[i] := by
  unfold bt; rw [dite_eq_left h]

theorem bt_of_ge {b : ByteArray} {i : Nat} (h : ¬ i < b.size) : bt b i = 0xFF := by
  unfold bt; rw [dite_eq_right h]

theorem bt_append_left {a b : ByteArray} {k : Nat} (h : k < a.size) :
    bt (a ++ b) k = bt a k := by
  rw [bt_of_lt (by simp [ByteArray.size_append]; omega), bt_of_lt h,
    ByteArray.getElem_append_left h]

theorem bt_append_right (a b : ByteArray) (k : Nat) :
    bt (a ++ b) (a.size + k) = bt b k := by
  rcases Nat.lt_or_ge k b.size with h | h
  · rw [bt_of_lt (by simp [ByteArray.size_append]; omega), bt_of_lt h,
      ByteArray.getElem_append_right (by omega)]
    congr 1
    omega
  · rw [bt_of_ge (by simp [ByteArray.size_append]; omega), bt_of_ge (by omega)]

@[inline] def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- Value of an uppercase hexadecimal digit, or `0xFF` if it is not one. -/
def hexDigitVal (c : UInt8) : UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then c - 0x30
  else if 0x41 ≤ c && c ≤ 0x46 then c - 0x37
  else 0xFF

/-! The scanner is total: every loop carries `fuel`, and each step consumes at
least one input byte, so `2 * b.size + 16` is always enough (`scan`).  Fuel
running out is fail-closed (the truncated result no longer matches the input,
so `parse` rejects it).  The explicit fuel lets Lean generate induction
principles, which the correctness proofs need. -/

mutual
  /-- Read a string body starting after the opening quote, up to and including
  the closing quote.  Raw text is copied once; escapes are decoded. -/
  def strGo (b : ByteArray) : Nat → Nat → Nat → ByteArray → Bool →
      Option (String × Nat)
    | 0, _, _, _, _ => none
    | fuel + 1, i, start, acc, saw =>
        let c := bt b i
        if c == 0x22 then
          let out := if saw then acc ++ b.extract start i else b.extract start i
          match String.fromUTF8? out with
          | some s => some (s, i + 1)
          | none => none
        else if c == 0x5C then
          let acc := if saw then acc ++ b.extract start i else b.extract start i
          let e := bt b (i + 1)
          if e == 0x62 then strGo b fuel (i + 2) (i + 2) (acc.push 0x08) true
          else if e == 0x74 then strGo b fuel (i + 2) (i + 2) (acc.push 0x09) true
          else if e == 0x6E then strGo b fuel (i + 2) (i + 2) (acc.push 0x0A) true
          else if e == 0x66 then strGo b fuel (i + 2) (i + 2) (acc.push 0x0C) true
          else if e == 0x72 then strGo b fuel (i + 2) (i + 2) (acc.push 0x0D) true
          else if e == 0x22 then strGo b fuel (i + 2) (i + 2) (acc.push 0x22) true
          else if e == 0x5C then strGo b fuel (i + 2) (i + 2) (acc.push 0x5C) true
          else if e == 0x75 && bt b (i + 2) == 0x30 && bt b (i + 3) == 0x30 then
            let h1 := hexDigitVal (bt b (i + 4))
            let h2 := hexDigitVal (bt b (i + 5))
            if h1 == 0xFF || h2 == 0xFF then none
            else
              let v := h1 * 0x10 + h2
              if v < 0x20 && v != 0x08 && v != 0x09 && v != 0x0A && v != 0x0C
                && v != 0x0D
              then strGo b fuel (i + 6) (i + 6) (acc.push v) true
              else none
          else none
        else if c < 0x20 then none
        else strGo b fuel (i + 1) start acc saw

  /-- Read a run of digits as a natural number. -/
  def digitsGo (b : ByteArray) : Nat → Nat → Nat → Nat × Nat
    | 0, i, acc => (acc, i)
    | fuel + 1, i, acc =>
        if isDigit (bt b i) then
          digitsGo b fuel (i + 1) (acc * 10 + ((bt b i) - 0x30).toNat)
        else (acc, i)

  /-- Read a canonical number. -/
  def num (b : ByteArray) : Nat → Nat → Option (Num × Nat)
    | 0, _ => none
    | fuel + 1, i =>
        let neg := bt b i == 0x2D
        let i := if neg then i + 1 else i
        let c := bt b i
        if c == 0x30 then
          -- a lone zero, possibly followed by a fraction
          frac b fuel (i + 1) neg 0
        else if 0x31 ≤ c && c ≤ 0x39 then
          let (ip, j) := digitsGo b fuel i 0
          frac b fuel j neg ip
        else none

  /-- The fraction of a number whose integer part is `ip` and whose last index is
  `i`.  Integers are returned when there is no `.`. -/
  def frac (b : ByteArray) : Nat → Nat → Bool → Nat → Option (Num × Nat)
    | 0, _, _, _ => none
    | fuel + 1, i, neg, ip =>
        if bt b i == 0x2E then
          if isDigit (bt b (i + 1)) then
            let (fp, j) := digitsGo b fuel (i + 1) 0
            let scale := j - (i + 1)
            let mantissa := ip * 10 ^ scale + fp
            if mantissa % 10 == 0 then none
            else
              let sign := if neg then -(Int.ofNat mantissa) else Int.ofNat mantissa
              some (Num.dec sign scale, j)
          else none
        else if neg && ip == 0 then none  -- `-0` is not canonical
        else
          let sign := if neg then -(Int.ofNat ip) else Int.ofNat ip
          some (Num.int sign, i)

  def arrGo (b : ByteArray) : Nat → Nat → List Json → Option (List Json × Nat)
    | 0, _, _ => none
    | fuel + 1, i, acc =>
        if acc.isEmpty && bt b i == 0x5D then some ([], i + 1)
        else
          match val b fuel i with
          | none => none
          | some (v, j) =>
              if bt b j == 0x5D then some ((v :: acc).reverse, j + 1)
              else if bt b j == 0x2C then arrGo b fuel (j + 1) (v :: acc)
              else none

  def objGo (b : ByteArray) : Nat → Nat → List KV → Option (List KV × Nat)
    | 0, _, _ => none
    | fuel + 1, i, acc =>
        if acc.isEmpty && bt b i == 0x7D then some ([], i + 1)
        else
          match strAt b fuel i with
          | none => none
          | some (k, j) =>
              if bt b j == 0x3A then
                match val b fuel (j + 1) with
                | none => none
                | some (v, j2) =>
                    if bt b j2 == 0x7D then
                      some ((KV.mk k v :: acc).reverse, j2 + 1)
                    else if bt b j2 == 0x2C then
                      objGo b fuel (j2 + 1) (KV.mk k v :: acc)
                    else none
              else none

  /-- `strAt` expects the opening quote. -/
  def strAt (b : ByteArray) : Nat → Nat → Option (String × Nat)
    | 0, _ => none
    | fuel + 1, i =>
        if bt b i == 0x22 then strGo b fuel (i + 1) (i + 1) .empty false
        else none

  /-- Read a JSON value. -/
  def val (b : ByteArray) : Nat → Nat → Option (Json × Nat)
    | 0, _ => none
    | fuel + 1, i =>
        let c := bt b i
        if c == 0x6E then
          if bt b (i + 1) == 0x75 && bt b (i + 2) == 0x6C && bt b (i + 3) == 0x6C
          then some (Json.null, i + 4) else none
        else if c == 0x74 then
          if bt b (i + 1) == 0x72 && bt b (i + 2) == 0x75 && bt b (i + 3) == 0x65
          then some (Json.bool true, i + 4) else none
        else if c == 0x66 then
          if bt b (i + 1) == 0x61 && bt b (i + 2) == 0x6C && bt b (i + 3) == 0x73
            && bt b (i + 4) == 0x65
          then some (Json.bool false, i + 5) else none
        else if c == 0x22 then
          match strAt b fuel i with
          | some (s, j) => some (Json.str s, j)
          | none => none
        else if c == 0x5B then
          match arrGo b fuel (i + 1) [] with
          | some (xs, j) => some (Json.arr xs, j)
          | none => none
        else if c == 0x7B then
          match objGo b fuel (i + 1) [] with
          | some (kvs, j) => some (Json.obj kvs, j)
          | none => none
        else if c == 0x2D || isDigit c then
          match num b fuel i with
          | some (n, j) => some (Json.num n, j)
          | none => none
        else none
end

/-! ## Entry points -/

/-- Fuel for a document of `n` bytes: every scan step consumes at least one
byte, so twice the length is a safe bound. -/
def scanFuel (n : Nat) : Nat := 2 * n + 16

/-- Scan a complete canonical document.  This is the input language layer: the
result is re-checked by `parse` before it is returned to callers.

Strings are decoded with `String.fromUTF8?`, which validates a string's bytes.
Every construct outside a string is ASCII, so a byte that is not valid UTF-8
can only be rejected by the syntax or by the string decoder: no separate
whole-input UTF-8 pass is needed.  This also keeps the scanner total on
arbitrary bytes instead of panicking in `String.fromUTF8!`. -/
def scanFast (b : ByteArray) : Option Json :=
  match val b (scanFuel b.size) 0 with
  | some (j, i) => if i == b.size then some j else none
  | none => none

/-- Fast parse with no verification: the input language is the raw scanner's. -/
def parseUnchecked (b : ByteArray) : Option Json := scanFast b

/-- Canonicality check used by `parse`: the verified `wfB` plus the byte
rendering.  Together these make acceptance sound. -/
@[inline] def canonicalB (b : ByteArray) (j : Json) : Bool :=
  wfB j && renderBytes j == b

theorem canonicalB_spec {b : ByteArray} {j : Json} (h : canonicalB b j = true) :
    j.WF ∧ Json.renderBytes j = b := by
  unfold canonicalB at h
  rw [Bool.and_eq_true] at h
  refine ⟨(wfB_iff j).1 h.1, ?_⟩
  rw [← renderBytes_eq]
  exact beq_iff_eq.mp h.2

/-- Scan and check, with no fallback.

Sound by `canonicalB_spec`: whatever this accepts is well formed and renders to
its input.  It is exactly the fast path of `parse`; the two differ only when
`scanFast` declines, where `parse` consults the verified reference parser and
this returns `none`.  So this is complete on every input the raw engine accepts
(`parseChecked_render_of_scanFast`), and it becomes complete on every canonical
rendering as soon as `scanFast_render` is proved.  Use it instead of `parse`
when a rejected document must not cost a second, `List Char` parse. -/
def parseChecked (b : ByteArray) : Option Json :=
  match scanFast b with
  | some j => if canonicalB b j then some j else none
  | none => none

/-- Soundness of the fallback-free path. -/
theorem parseChecked_sound {b : ByteArray} {j : Json} (h : parseChecked b = some j) :
    j.WF ∧ Json.renderBytes j = b := by
  unfold parseChecked at h
  split at h
  · next j' _ =>
      split at h
      · next hc =>
          simp only [Option.some.injEq] at h
          subst h
          exact canonicalB_spec hc
      · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- Conditional completeness of the fallback-free path: it accepts every
canonical rendering whose raw scan succeeds.  `scanFast_render` is precisely
the missing hypothesis, so this is where the fallback would be retired. -/
theorem parseChecked_render_of_scanFast {j : Json} (hwf : j.WF)
    (h : scanFast (renderBytes j) = some j) : parseChecked (renderBytes j) = some j := by
  have hc : canonicalB (renderBytes j) j = true := by
    unfold canonicalB
    rw [Bool.and_eq_true]
    exact ⟨(wfB_iff j).2 hwf, by simp⟩
  unfold parseChecked
  rw [h]
  simp [hc]

/-- Verified parse: the checked fast path, then the verified reference parser.

The fallback covers both ways the fast path can decline (the scanner rejects,
or it accepts a value that fails `canonicalB`), so `parse_complete` holds
whatever the raw scanner does, and the accepted language is exactly the
canonical byte renderings.  `parseChecked` is the same engine without the
fallback; this definition is `parseChecked` followed by the reference parser. -/
def parse (b : ByteArray) : Option Json :=
  match parseChecked b with
  | some j => some j
  | none => LeanJson.parseBytes b

/-- On the fast path `parse` and `parseChecked` are the same function: the
fallback is consulted only where `parseChecked` returns `none`. -/
theorem parse_eq_parseChecked_of_canonicalB {b : ByteArray} {j : Json}
    (hs : scanFast b = some j) (hc : canonicalB b j = true) :
    parse b = parseChecked b := by
  unfold parse parseChecked
  rw [hs]
  simp [hc]

/-- Soundness: whatever `parse` returns is well formed and renders to the
input.  Holds for either branch. -/
theorem parse_sound {b : ByteArray} {j : Json} (h : parse b = some j) :
    j.WF ∧ Json.renderBytes j = b := by
  unfold parse at h
  split at h
  · next j' hc =>
      simp only [Option.some.injEq] at h
      subst h
      exact parseChecked_sound hc
  · exact LeanJson.parseBytes_sound h

/-- Completeness: every canonical rendering parses, whatever the scanner does. -/
theorem parse_complete {b : ByteArray} {j : Json} (hwf : j.WF)
    (hb : Json.renderBytes j = b) : parse b = some j := by
  have href : LeanJson.parseBytes b = some j := by
    rw [← hb]
    exact LeanJson.parseBytes_render j hwf
  unfold parse
  split
  · next j' hc =>
      obtain ⟨hwf', hb'⟩ := parseChecked_sound hc
      have heq : j' = j := renderBytes_injective hwf' hwf (by rw [hb', hb])
      rw [heq]
  · exact href

/-- The complete scanner.  It uses `scanFast` when that result passes the
canonicality check and otherwise the verified reference parser, so it never
rejects a canonical rendering.  `parseUnchecked` exposes the raw `scanFast`
engine for callers that accept its input language on trust. -/
def scan (b : ByteArray) : Option Json := parse b

/-- Scanner completeness: every well-formed value's rendering is scanned back
to that value.  This is the statement that `parseUnchecked`/`scanFast` would
need in order to replace the fallback; for the complete `scan` it follows from
`parse_complete`. -/
theorem scan_render (j : Json) (hwf : j.WF) : scan (renderBytes j) = some j := by
  rw [scan, renderBytes_eq]
  exact parse_complete hwf rfl

/-- The accepted language is exactly the canonical byte renderings of
well-formed values. -/
theorem parse_iff (b : ByteArray) (j : Json) :
    parse b = some j ↔ j.WF ∧ Json.renderBytes j = b := by
  constructor
  · exact parse_sound
  · rintro ⟨hwf, hb⟩
    exact parse_complete hwf hb

/-! ### String entry points -/

/-- Parse a canonical document from a `String` (one copy to bytes). -/
def parseString (s : String) : Option Json := parse s.toUTF8

/-- `String`-level statement of `parse_iff`: `parseString` and `render` are
mutually inverse on canonical texts. -/
theorem parseString_iff (s : String) (j : Json) :
    parseString s = some j ↔ j.WF ∧ j.render = s := by
  rw [parseString, parse_iff]
  constructor
  · rintro ⟨hwf, hb⟩
    refine ⟨hwf, String.toByteArray_inj.mp ?_⟩
    show j.render.toByteArray = s.toByteArray
    exact hb
  · rintro ⟨hwf, hb⟩
    refine ⟨hwf, ?_⟩
    show j.render.toUTF8 = s.toUTF8
    rw [hb]

theorem parseString_render (j : Json) (hwf : j.WF) : parseString j.render = some j :=
  (parseString_iff _ _).2 ⟨hwf, rfl⟩

end Fast
end LeanJson
