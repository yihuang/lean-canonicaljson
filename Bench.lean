/-
  Native benchmark harness (not part of the library target).  Inputs cycle
  through a small array so the C compiler cannot hoist the measured work.
-/
import LeanJson
import LeanJson.Fast
open LeanJson

def benchArr (name : String) (n : Nat) (xs : Array α) (dflt : α) (f : α → Nat) : IO Unit := do
  let mut acc := 0
  acc := acc + f dflt
  let t0 ← IO.monoNanosNow
  for i in [:n] do
    acc := acc + f (xs.getD (i % xs.size) dflt)
  let t1 ← IO.monoNanosNow
  let us := (t1 - t0).toFloat / n.toFloat / 1000.0
  IO.println s!"{name}: {us} us/iter (ck {acc % 1000003})"

def mkDoc (n : Nat) : String :=
  "{" ++ String.intercalate "," (List.range n |>.map fun i =>
    s!"\"key{i}\":[1,2.5,true,null,\"some text value {i}\"," ++ "{\"n\":" ++ toString i ++ "}]") ++ "}"

def main : IO Unit := do
  let some d1 := canonicalize (mkDoc 2000) | do IO.println "canon1"; return
  let some d2 := canonicalize (mkDoc 2000) | do IO.println "canon2"; return
  let some j := parse d1 | do IO.println "parse"; return
  IO.println s!"doc: {d1.utf8ByteSize} bytes"
  benchArr "parse(String)          " 100 #[d1, d2] d1 (fun s => (parse s).isSome.toNat)
  benchArr "parseBytes(ref)        " 100 #[d1.toUTF8, d2.toUTF8] d1.toUTF8 (fun b => (parseBytes b).isSome.toNat)
  benchArr "render(String)         " 100 #[j, j] j (fun j => j.render.utf8ByteSize)
  benchArr "renderBytes(ref)       " 100 #[j, j] j (fun j => j.renderBytes.size)
  benchArr "wfB                    " 100 #[j, j] j (fun j => (wfB j).toNat)
  IO.println s!"fast agree: {(Fast.parse d1.toUTF8).map Json.renderBytes == some d1.toUTF8} / {(Fast.parseUnchecked d1.toUTF8).isSome}"
  benchArr "Fast.parse (checked)   " 100 #[d1.toUTF8, d2.toUTF8] d1.toUTF8 (fun b => (Fast.parse b).isSome.toNat)
  benchArr "Fast.parseUnchecked    " 100 #[d1.toUTF8, d2.toUTF8] d1.toUTF8 (fun b => (Fast.parseUnchecked b).isSome.toNat)
  -- rejected input: the raw scan succeeds (valid syntax) but the check fails
  -- (unsorted keys), so `parse` pays the reference parse and `parseChecked` not
  let raw := mkDoc 2000
  IO.println s!"raw doc (unsorted keys): {raw.utf8ByteSize} bytes, \
checked={(Fast.parseChecked raw.toUTF8).isSome}, both reject={(Fast.parse raw.toUTF8).isSome}"
  benchArr "Fast.parse (rejected)  " 20 #[raw] raw (fun s => (Fast.parse s.toUTF8).isSome.toNat)
  benchArr "Fast.parseChecked (rej)" 20 #[raw] raw (fun s => (Fast.parseChecked s.toUTF8).isSome.toNat)
  benchArr "Fast.render            " 100 #[j, j] j (fun j => (Fast.render j).utf8ByteSize)
  benchArr "Fast.renderBytes       " 100 #[j, j] j (fun j => (Fast.renderBytes j).size)
  benchArr "Fast.parse(s.toUTF8)   " 100 #[d1, d2] d1 (fun s => (Fast.parse s.toUTF8).isSome.toNat)
  benchArr "toUTF8                 " 100 #[d1, d2] d1 (fun s => s.toUTF8.size)
  benchArr "String eq (render)     " 100 #[d1, d2] d1 (fun s => (Fast.render j == s).toNat)
  benchArr "ByteArray eq (render)  " 100 #[d1.toUTF8, d2.toUTF8] d1.toUTF8 (fun b => (Fast.renderBytes j == b).toNat)
  let b1 := ByteArray.mk (Array.replicate 400000 97)
  let b2 := ByteArray.mk (Array.replicate 400000 97)
  benchArr "loop: Nat get! 400K    " 100 #[b1, b2] b1 (fun b => Id.run do
    let mut i := 0
    let mut s := 0
    while i < b.size do
      s := s + (b.get! i).toNat
      i := i + 1
    return s)
  benchArr "loop: USize uget 400K  " 100 #[b1, b2] b1 (fun b => Id.run do
    let mut i : USize := 0
    let n := b.size
    let mut s := 0
    while h : i.toNat < n do
      s := s + (b.uget i h).toNat
      i := i + 1
    return s)
  let s1 := String.ofList (List.range 100000 |>.map fun i => Char.ofNat (0x61 + i % 26))
  let s2 := String.ofList (List.range 100000 |>.map fun i => Char.ofNat (0x61 + i % 26))
  benchArr "builder: foldl push    " 100 #[s1, s2] s1 (fun s => (String.foldl (fun acc c => acc.push c) "" s).utf8ByteSize)
  benchArr "builder: ofList toList " 100 #[s1, s2] s1 (fun s => (String.ofList s.toList).utf8ByteSize)
