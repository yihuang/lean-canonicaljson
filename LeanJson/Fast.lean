/-
  Public fast JSON parser, built on the raw byte scanner in `FastCore` and the
  proof that the scanner accepts every canonical rendering
  (`FastRenderProof.scanFast_render`).
-/
import LeanJson.FastCore
import LeanJson.FastRenderProof

set_option maxHeartbeats 1000000

namespace LeanJson

namespace Fast

/-- Verified parse: the checked fast path.  Completeness does not need a
fallback because `scanFast_render` proves that the raw scanner accepts every
canonical rendering. -/
def parse (b : ByteArray) : Option Json := parseChecked b

/-- The fallback-free parser is definitionally the checked fast path. -/
theorem parse_eq_parseChecked (b : ByteArray) : parse b = parseChecked b := rfl

/-- On any input where the raw scan succeeds and passes `canonicalB`, `parse`
and `parseChecked` agree. -/
theorem parse_eq_parseChecked_of_canonicalB {b : ByteArray} {j : Json}
    (_hs : scanFast b = some j) (_hc : canonicalB b j = true) :
    parse b = parseChecked b := rfl

/-- Soundness: whatever `parse` returns is well formed and renders to the
input. -/
theorem parse_sound {b : ByteArray} {j : Json} (h : parse b = some j) :
    j.WF ∧ Json.renderBytes j = b :=
  parseChecked_sound h

/-- Completeness: every canonical rendering parses.  This uses
`scanFast_render`, so there is no reference-parser fallback. -/
theorem parse_complete {b : ByteArray} {j : Json} (hwf : j.WF)
    (hb : Json.renderBytes j = b) : parse b = some j := by
  have hb' : renderBytes j = b := by rw [renderBytes_eq]; exact hb
  rw [← hb']
  unfold parse
  exact parseChecked_render_of_scanFast hwf (scanFast_render j hwf)

/-- The complete scanner is the verified parser. -/
def scan (b : ByteArray) : Option Json := parse b

/-- Scanner completeness: every well-formed value's rendering is scanned back
to that value. -/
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

/-- `String`-level statement of `parse_iff`. -/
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
