/-
  The type-level refined interface: `Canon` is a `Json` value together with a
  proof of `Json.WF`, i.e. a canonical number/string and strictly increasing
  (hence unique) object keys at every level.  All round-trip theorems are
  stated on `Canon` and therefore carry no side conditions.

  `Json` remains the raw syntax tree; use `Canon` (or the smart constructors
  below) whenever the canonical guarantee matters.
-/
import LeanJson.Soundness
import LeanJson.Decidable

namespace LeanJson

/-- A canonical JSON value: numbers and strings are canonical and object keys
are strictly increasing (code-point lexicographic order) at every level, so
duplicates are impossible. -/
structure Canon where
  val : Json
  wf : val.WF

namespace Canon

instance : Coe Canon Json := ⟨Canon.val⟩

/-! ## Reading: parser and printer -/

/-- Canonical rendering. -/
def render (c : Canon) : String := Json.render c.val

instance : ToString Canon := ⟨render⟩
instance : Repr Canon := ⟨fun c _ => render c⟩

/-- Parse a document into a canonical value.  The refinement proof is supplied
by parser soundness, so no runtime well-formedness check is needed. -/
def parse (s : String) : Option Canon :=
  match h : LeanJson.parse s with
  | some j => some ⟨j, (LeanJson.parse_sound h).1⟩
  | none => none

theorem parse_render (c : Canon) : parse c.render = some c := by
  have h : LeanJson.parse (Json.render c.val) = some c.val :=
    LeanJson.parse_render c.val c.wf
  unfold parse render
  split
  · rename_i j hj
    have hj' : j = c.val := by
      rw [h] at hj
      exact (Option.some.inj hj).symm
    subst hj'
    rfl
  · rename_i hj
    rw [h] at hj
    exact absurd hj (by simp)

/-- Soundness for canonical values: whatever the parser accepts is exactly the
canonical rendering of the returned value. -/
theorem parse_sound {s : String} {c : Canon} (h : parse s = some c) : s = c.render := by
  unfold parse at h
  split at h
  · rename_i j hj
    simp only [Option.some.injEq] at h
    subst h
    exact (LeanJson.parse_sound hj).2.symm
  · exact absurd h (by simp)

/-- The parser accepts exactly the canonical texts. -/
theorem parse_render_iff (s : String) (c : Canon) : parse s = some c ↔ c.render = s := by
  constructor
  · intro h; exact (parse_sound h).symm
  · rintro rfl; exact parse_render c

/-- `render` is injective on canonical values. -/
theorem render_injective : Function.Injective render := by
  intro c d h
  have hc := parse_render c
  have hd := parse_render d
  rw [h] at hc
  exact Option.some.inj (hc.symm.trans hd)

/-! ## Construction

The object constructor takes a proof that the keys are strictly increasing:
this is the type-level guarantee.  `obj?` checks the order at runtime instead
of asking for a proof. -/

def null : Canon := ⟨.null, by simp [Json.WF]⟩

def bool (b : Bool) : Canon := ⟨.bool b, by simp [Json.WF]⟩

def num (n : Num) (hn : n.WF) : Canon := ⟨.num n, by simpa [Json.WF] using hn⟩

/-- An integer value (Lean's `Int` is arbitrary precision and has no `-0`). -/
def int (n : Int) : Canon := ⟨.num (.int n), by simp [Json.WF, Num.WF]⟩

def str (s : JStr) (hs : JStr.WF s) : Canon := ⟨.str s, by simpa [Json.WF] using hs⟩

/-- A string from a Lean `String` (which contains no lone surrogates). -/
def ofString (s : String) : Canon := str (JStr.ofString s) (JStr.ofString_wf s)

def arr (xs : List Canon) : Canon :=
  ⟨.arr (xs.map Canon.val), by
    simp only [Json.WF]
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact c.wf⟩

/-- Build an object whose members are given in strictly increasing key order.
The proof argument is the canonical-order guarantee. -/
def obj (kvs : List (JStr × Canon)) (hk : ∀ p ∈ kvs, JStr.WF p.1)
    (hs : SortedStrings (kvs.map Prod.fst)) : Canon :=
  ⟨.obj (kvs.map fun m => KV.mk m.1 m.2.val), by
    simp only [Json.WF]
    refine ⟨?_, ?_, ?_⟩
    · simpa [SortedKeys, memberKeys, List.map_map, KV.key, Function.comp_def] using hs
    · intro m hm
      obtain ⟨⟨k, c⟩, hmem, rfl⟩ := List.mem_map.1 hm
      exact hk (k, c) hmem
    · intro m hm
      obtain ⟨⟨k, c⟩, -, rfl⟩ := List.mem_map.1 hm
      exact c.wf⟩

/-- Build an object from members in arbitrary order, checking (and requiring)
canonical key order and valid key code points. -/
def obj? (kvs : List (JStr × Canon)) : Option Canon :=
  if h : sortedStringsB (kvs.map Prod.fst) = true ∧
      kvs.all (fun p => JStr.wfB p.1) = true then
    some (obj kvs
      (fun p hp => JStr.wfB_iff p.1 |>.1 (List.all_eq_true.1 h.2 p hp))
      ((sortedStringsB_iff _).1 h.1))
  else
    none

/-- Refine a raw syntax tree, checking well-formedness at every level. -/
def ofJson? (j : Json) : Option Canon :=
  if h : j.WF then some ⟨j, h⟩ else none

end Canon

end LeanJson
