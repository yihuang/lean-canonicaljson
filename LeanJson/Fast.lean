/-
  A byte-level scanner and printer for canonical JSON.

  `Json.chars`/`parse` (the verified core) work on `List Char`; that is the right
  level for the specification and its proofs, but it allocates one cons cell per
  character.  This module is the execution engine: it prints into a single
  `String` with `String.push` (amortised in-place growth) and parses with a
  `ByteArray` cursor, never materialising `List Char`.

  Trust boundary: `render` is proved equal to `Json.render` (`render_eq`), and
  `parse` re-checks its scanner against that rendering plus the verified `wfB`,
  so its soundness is a theorem (`parse_sound`) even though the scanner itself
  is not verified.  Scanner completeness (acceptance of every canonical text) is
  exercised by differential tests against the reference parser.

  On a 120 KB canonical document (2000 objects) the print path is ~4.6x and the
  checked parse ~3.3x faster than the `List Char` reference; without the check
  the scanner is ~5.7x faster (`lake build bench`).
-/
import LeanJson.Bytes

namespace LeanJson
namespace Fast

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
    | .num n => acc ++ n.render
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
        rw [into, Json.chars, String.toList_append, Num.render, String.toList_ofList]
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


/-! ## Scanning -/

/-- Byte at `i`, or `0xFF` past the end.  `0xFF` never occurs in valid UTF-8,
so it doubles as an end-of-input marker. -/
@[inline] def bt (b : ByteArray) (i : Nat) : UInt8 :=
  if i < b.size then b.get! i else 0xFF

@[inline] def isDigit (c : UInt8) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- Value of an uppercase hexadecimal digit, or `0xFF` if it is not one. -/
def hexDigitVal (c : UInt8) : UInt8 :=
  if 0x30 ≤ c && c ≤ 0x39 then c - 0x30
  else if 0x41 ≤ c && c ≤ 0x46 then c - 0x37
  else 0xFF

mutual
  /-- Read a string body starting after the opening quote, up to and including
  the closing quote.  Raw text is copied once; escapes are decoded. -/
  partial def strGo (b : ByteArray) (i start : Nat) (acc : ByteArray)
      (saw : Bool) : Option (String × Nat) :=
    let c := bt b i
    if c == 0x22 then
      let out := if saw then acc ++ b.extract start i else b.extract start i
      some (String.fromUTF8! out, i + 1)
    else if c == 0x5C then
      let acc := if saw then acc ++ b.extract start i else b.extract start i
      match escByte b (i + 1) with
      | some (v, j) => strGo b j j (acc.push v) true
      | none => none
    else if c < 0x20 then none
    else strGo b (i + 1) start acc saw

  /-- Decode one escape starting after the backslash: the byte it stands for and
  the next index.  Only the canonical spellings are accepted. -/
  partial def escByte (b : ByteArray) (i : Nat) : Option (UInt8 × Nat) :=
    let c := bt b i
    if c == 0x62 then some (0x08, i + 1)      -- b
    else if c == 0x74 then some (0x09, i + 1) -- t
    else if c == 0x6E then some (0x0A, i + 1) -- n
    else if c == 0x66 then some (0x0C, i + 1) -- f
    else if c == 0x72 then some (0x0D, i + 1) -- r
    else if c == 0x22 then some (0x22, i + 1) -- "
    else if c == 0x5C then some (0x5C, i + 1) -- \
    else if c == 0x75 && bt b (i + 1) == 0x30 && bt b (i + 2) == 0x30 then
      let h1 := hexDigitVal (bt b (i + 3))
      let h2 := hexDigitVal (bt b (i + 4))
      if h1 == 0xFF || h2 == 0xFF then none
      else
        let v := h1 * 0x10 + h2
        if v < 0x20 && v != 0x08 && v != 0x09 && v != 0x0A && v != 0x0C && v != 0x0D
        then some (v, i + 5) else none
    else none

  /-- Read a run of digits as a natural number. -/
  partial def digitsGo (b : ByteArray) (i : Nat) (acc : Nat) : Nat × Nat :=
    if isDigit (bt b i) then
      digitsGo b (i + 1) (acc * 10 + ((bt b i) - 0x30).toNat)
    else (acc, i)

  /-- Read a canonical number. -/
  partial def num (b : ByteArray) (i : Nat) : Option (Num × Nat) :=
    let neg := bt b i == 0x2D
    let i := if neg then i + 1 else i
    let c := bt b i
    if c == 0x30 then
      -- a lone zero, possibly followed by a fraction
      frac b (i + 1) neg 0
    else if 0x31 ≤ c && c ≤ 0x39 then
      let (ip, j) := digitsGo b i 0
      frac b j neg ip
    else none

  /-- The fraction of a number whose integer part is `ip` and whose last index is
  `i`.  Integers are returned when there is no `.`. -/
  partial def frac (b : ByteArray) (i : Nat) (neg : Bool) (ip : Nat) :
      Option (Num × Nat) :=
    if bt b i == 0x2E then
      if isDigit (bt b (i + 1)) then
        let (fp, j) := digitsGo b (i + 1) 0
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

  partial def arrGo (b : ByteArray) (i : Nat) (acc : List Json) : Option (List Json × Nat) :=
    if acc.isEmpty && bt b i == 0x5D then some ([], i + 1)
    else
      match val b i with
      | none => none
      | some (v, j) =>
          if bt b j == 0x5D then some ((v :: acc).reverse, j + 1)
          else if bt b j == 0x2C then arrGo b (j + 1) (v :: acc)
          else none

  partial def objGo (b : ByteArray) (i : Nat) (acc : List KV) : Option (List KV × Nat) :=
    if acc.isEmpty && bt b i == 0x7D then some ([], i + 1)
    else
      match strAt b i with
      | none => none
      | some (k, j) =>
          if bt b j == 0x3A then
            match val b (j + 1) with
            | none => none
            | some (v, j2) =>
                if bt b j2 == 0x7D then some ((KV.mk k v :: acc).reverse, j2 + 1)
                else if bt b j2 == 0x2C then objGo b (j2 + 1) (KV.mk k v :: acc)
                else none
          else none

  /-- `strAt` expects the opening quote. -/
  partial def strAt (b : ByteArray) (i : Nat) : Option (String × Nat) :=
    if bt b i == 0x22 then strGo b (i + 1) (i + 1) .empty false else none

  /-- Read a JSON value. -/
  partial def val (b : ByteArray) (i : Nat) : Option (Json × Nat) :=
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
      match strAt b i with
      | some (s, j) => some (Json.str s, j)
      | none => none
    else if c == 0x5B then
      match arrGo b (i + 1) [] with
      | some (xs, j) => some (Json.arr xs, j)
      | none => none
    else if c == 0x7B then
      match objGo b (i + 1) [] with
      | some (kvs, j) => some (Json.obj kvs, j)
      | none => none
    else if c == 0x2D || isDigit c then
      match num b i with
      | some (n, j) => some (Json.num n, j)
      | none => none
    else none
end

/-- Scan a complete canonical document.  No proofs attached: callers either use
`parse` (which re-checks the result) or accept the input language on trust. -/
def scan (b : ByteArray) : Option Json :=
  if b.validateUTF8 then
    match val b 0 with
    | some (j, i) => if i == b.size then some j else none
    | none => none
  else none

/-- Fast parse with no verification: the input language is the scanner's. -/
def parseUnchecked (b : ByteArray) : Option Json := scan b

/-- Canonicality check used by `parse`: the verified `wfB` plus the byte
rendering.  Together these make acceptance sound. -/
@[inline] def canonicalB (b : ByteArray) (j : Json) : Bool :=
  wfB j && renderBytes j == b

/-- Fast, sound parse: a scan followed by the verified canonicality check. -/
def parse (b : ByteArray) : Option Json :=
  match scan b with
  | some j => if canonicalB b j then some j else none
  | none => none

theorem parse_sound {b : ByteArray} {j : Json} (h : parse b = some j) :
    j.WF ∧ Json.renderBytes j = b := by
  unfold parse at h
  split at h
  · next j' _ =>
      split at h
      · next hc =>
          simp only [Option.some.injEq] at h
          subst h
          unfold canonicalB at hc
          rw [Bool.and_eq_true] at hc
          refine ⟨(wfB_iff _).1 hc.1, ?_⟩
          rw [← renderBytes_eq]
          exact beq_iff_eq.mp hc.2
      · simp at h
  · simp at h

/-- Whatever the fast parser accepts, the verified parser accepts too. -/
theorem parse_accepts {b : ByteArray} {j : Json} (h : parse b = some j) :
    LeanJson.parseBytes b = some j := by
  obtain ⟨hwf, hb⟩ := parse_sound h
  rw [← hb]
  exact LeanJson.parseBytes_render j hwf

end Fast
end LeanJson
