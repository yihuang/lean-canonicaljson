/-
  Byte-oriented interface: canonical text as `ByteArray`.

  The verified core states the canonical form on `List Char` (`Json.chars`) and
  proves that `parse` accepts exactly those texts.  That is the right level for
  the specification and its proofs: one `Char` per construct makes the
  inductions structural.  But JSON is bytes on the wire, so the public entry
  points should also speak bytes.  This module adds that boundary and nothing
  else: `renderBytes` is the UTF-8 encoding of `Json.chars`, and `parseBytes`
  decodes UTF-8 and then runs the proved character-level parser.

  Because Lean `String`s *are* UTF-8 byte arrays (`String.toUTF8` is
  `String.toByteArray`), the two interfaces agree definitionally, and all
  guarantees below are corollaries of `parse_render` and `parse_sound`; no new
  proof about parsing is needed.  The only new facts are the two halves of the
  encode/decode round-trip for `String`:

  * `String.fromUTF8?_utf8Encode_ofList`: decoding the encoding returns the
    original string;
  * `String.toUTF8_of_fromUTF8?`: successful decoding re-encodes to the
    original bytes.

  Consequences worth noting:

  * `parseBytes` rejects byte arrays that are not valid UTF-8.  This is new at
    the byte boundary — a `String` input can never be invalid — but it is *not*
    a replacement for rejecting lone-surrogate escapes: `\uD800` is plain ASCII
    and therefore valid UTF-8, and is still rejected by the escape parser.
  * Byte comparison is not code-point comparison once escapes are involved
    (`"\u0000"` starts with `0x5C`, sorting after `"a"`), so key order is still
    decided on decoded characters, exactly as before.
-/
import LeanJson.Canon
import LeanJson.Canonicalize

/-! ## UTF-8 encode/decode round-trip facts -/

namespace String

/-- Decoding the UTF-8 encoding of a character list returns the corresponding
string.  This is the bridge from bytes back to the verified `List Char` core. -/
theorem fromUTF8?_utf8Encode_ofList (l : List Char) :
    String.fromUTF8? l.utf8Encode = some (String.ofList l) := by
  unfold String.fromUTF8?
  rw [dite_eq_left (show l.utf8Encode.IsValidUTF8 from .intro l rfl)]
  rfl

/-- Decoding a string's own bytes returns that string. -/
@[simp]
theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  obtain ⟨l, rfl⟩ := s.exists_eq_ofList
  rw [String.toUTF8, String.toByteArray_ofList]
  exact String.fromUTF8?_utf8Encode_ofList l

/-- Successful decoding re-encodes to the original bytes: the byte interface
cannot accept a `ByteArray` that is not the encoding of what it returns. -/
theorem toUTF8_of_fromUTF8? {b : ByteArray} {s : String}
    (h : String.fromUTF8? b = some s) : s.toUTF8 = b := by
  unfold String.fromUTF8? at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rfl
  · simp at h

end String

namespace LeanJson

/-! ## Rendering -/

/-- Canonical rendering as UTF-8 bytes.  For well-formed values these are
exactly the bytes of `Json.render`. -/
def Json.renderBytes (j : Json) : ByteArray := j.render.toUTF8

@[simp]
theorem Json.renderBytes_eq_toUTF8 (j : Json) : j.renderBytes = j.render.toUTF8 := rfl

/-- The byte rendering is the UTF-8 encoding of the canonical character
sequence, i.e. of the specification-level rendering. -/
theorem Json.renderBytes_eq_utf8Encode (j : Json) : j.renderBytes = j.chars.utf8Encode := by
  simp [Json.renderBytes, Json.render, String.toUTF8, String.toByteArray_ofList]

/-! ## Parsing -/

/-- Parse a canonical JSON document from UTF-8 bytes.  Inputs that are not
valid UTF-8 are rejected before the character-level parser runs. -/
def parseBytes (b : ByteArray) : Option Json :=
  match String.fromUTF8? b with
  | some s => parse s
  | none => none

/-- The byte parser on the encoding of a `String` is the `String` parser. -/
theorem parseBytes_toUTF8 (s : String) : parseBytes s.toUTF8 = parse s := by
  unfold parseBytes
  rw [String.fromUTF8?_toUTF8]

/-- Rendering and re-parsing bytes is the character-level round trip; the
byte layer adds no behaviour of its own. -/
theorem parseBytes_renderBytes (j : Json) : parseBytes j.renderBytes = parse j.render := by
  unfold parseBytes Json.renderBytes Json.render
  rw [String.toUTF8, String.toByteArray_ofList, String.fromUTF8?_utf8Encode_ofList]

/-- Printing bytes followed by parsing bytes is the identity on well-formed
values. -/
theorem parseBytes_render (j : Json) (hj : j.WF) : parseBytes j.renderBytes = some j := by
  rw [parseBytes_renderBytes, parse_render j hj]

/-- Soundness at the byte boundary: whatever the byte parser accepts is the
encoding of a well-formed value. -/
theorem parseBytes_sound {b : ByteArray} {j : Json} (h : parseBytes b = some j) :
    j.WF ∧ j.renderBytes = b := by
  unfold parseBytes at h
  split at h
  · next s hs =>
      obtain ⟨hwf, hr⟩ := parse_sound h
      refine ⟨hwf, ?_⟩
      show j.render.toUTF8 = b
      rw [hr, String.toUTF8_of_fromUTF8? hs]
  · exact absurd h (by simp)

/-- The byte parser accepts exactly the byte renderings of well-formed
values. -/
theorem parseBytes_iff (b : ByteArray) (j : Json) :
    parseBytes b = some j ↔ j.WF ∧ j.renderBytes = b := by
  constructor
  · exact parseBytes_sound
  · rintro ⟨hwf, hb⟩
    rw [← hb]
    exact parseBytes_render j hwf

/-- Some value parses iff the bytes are the rendering of a well-formed value. -/
theorem parseBytes_some_iff (b : ByteArray) :
    (∃ j, parseBytes b = some j) ↔ ∃ j : Json, j.WF ∧ j.renderBytes = b := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, parseBytes_sound hj⟩
  · rintro ⟨j, hwf, hb⟩
    rw [← hb]
    exact ⟨j, parseBytes_render j hwf⟩

/-- Byte rendering is injective on well-formed values. -/
theorem renderBytes_injective {j k : Json} (hj : j.WF) (hk : k.WF)
    (h : j.renderBytes = k.renderBytes) : j = k := by
  have h' : j.render.toUTF8 = k.render.toUTF8 := h
  exact render_injective hj hk (String.toByteArray_inj.mp h')

/-- The byte-level bijection: `parseBytes` and `renderBytes` are mutually
inverse on well-formed values and their canonical byte sequences. -/
theorem parseBytes_renderBytes_bijection :
    (∀ j : { j : Json // j.WF }, parseBytes j.val.renderBytes = some j.val) ∧
    (∀ j k : { j : Json // j.WF }, j.val.renderBytes = k.val.renderBytes → j = k) := by
  constructor
  · intro j
    exact parseBytes_render j.val j.property
  · intro j k h
    exact Subtype.ext (renderBytes_injective j.property k.property h)

/-! ## The refined interface -/

namespace Canon

/-- Canonical rendering as UTF-8 bytes. -/
def renderBytes (c : Canon) : ByteArray := Json.renderBytes c.val

@[simp]
theorem renderBytes_eq (c : Canon) : c.renderBytes = Json.renderBytes c.val := rfl

/-- Parse a canonical document from UTF-8 bytes.  The refinement proof is
supplied by byte-level soundness, so no runtime check is needed. -/
def parseBytes (b : ByteArray) : Option Canon :=
  match h : LeanJson.parseBytes b with
  | some j => some ⟨j, (LeanJson.parseBytes_sound h).1⟩
  | none => none

theorem parseBytes_render (c : Canon) : parseBytes c.renderBytes = some c := by
  have hc : LeanJson.parseBytes c.val.render.toUTF8 = some c.val :=
    LeanJson.parseBytes_render c.val c.wf
  unfold parseBytes renderBytes Json.renderBytes
  split
  · next j hj =>
      rw [hc] at hj
      simp only [Option.some.injEq] at hj
      subst hj
      rfl
  · next hn =>
      rw [hc] at hn
      simp at hn

/-- The refined byte parser accepts exactly the renderings of canonical
values. -/
theorem parseBytes_render_iff (b : ByteArray) (c : Canon) :
    parseBytes b = some c ↔ c.renderBytes = b := by
  constructor
  · intro h
    have hval : LeanJson.parseBytes b = some c.val := by
      unfold parseBytes at h
      split at h
      · next j hj =>
          simp only [Option.some.injEq] at h
          rw [← h]
          exact hj
      · exact absurd h (by simp)
    exact (LeanJson.parseBytes_sound hval).2
  · rintro rfl
    exact parseBytes_render c

/-- Byte rendering of canonical values is injective. -/
theorem renderBytes_injective : Function.Injective renderBytes := by
  intro c d h
  have hc := parseBytes_render c
  have hd := parseBytes_render d
  rw [h] at hc
  exact Option.some.inj (hc.symm.trans hd)

end Canon

/-! ## Canonicalising bytes -/

/-- Canonicalise an arbitrary JSON document supplied as UTF-8 bytes.  Invalid
UTF-8 and invalid JSON are both rejected; the result is re-checked with the
verified `wfB`, so these bytes are the canonical rendering of a well-formed
value. -/
def canonicalizeBytes (b : ByteArray) : Option ByteArray :=
  match String.fromUTF8? b with
  | some s => (canonicalize s).map String.toUTF8
  | none => none

/-- Canonicalising decoded text and re-encoding is the byte canonicaliser. -/
theorem canonicalizeBytes_toUTF8 (s : String) :
    canonicalizeBytes s.toUTF8 = (canonicalize s).map String.toUTF8 := by
  unfold canonicalizeBytes
  rw [String.fromUTF8?_toUTF8]

/-- Whatever the byte canonicaliser accepts is the rendering of a well-formed
value. -/
theorem canonicalizeBytes_sound {b out : ByteArray} (h : canonicalizeBytes b = some out) :
    ∃ j : Json, j.WF ∧ j.renderBytes = out := by
  unfold canonicalizeBytes at h
  split at h
  · next s _ =>
      cases ht : canonicalize s with
      | none => simp [ht] at h
      | some t =>
          simp only [ht, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨j, hwf, hr⟩ := canonicalize_sound ht
          exact ⟨j, hwf, by rw [Json.renderBytes_eq_toUTF8, hr]⟩
  · exact absurd h (by simp)

end LeanJson
