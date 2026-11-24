/-
  Test driver: reads JSON documents separated by the ASCII record separator
  (U+001E) on stdin and writes the canonical form of each (or `<REJECT>`),
  one per line.  U+001E cannot occur inside a JSON string because it can only
  be represented as an escape, so the protocol is unambiguous.
-/
import LeanJson.Canonicalize
import LeanJson.Parser
import LeanJson.Fast

open LeanJson

def splitOn (sep : Char) : List Char → List (List Char)
  | [] => []
  | cs =>
      let rec go : List Char → List Char → List (List Char)
        | acc, [] => [acc.reverse]
        | acc, c :: rest => if c = sep then acc.reverse :: go [] rest else go (c :: acc) rest
      go [] cs

def main (args : List String) : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let strict := args.contains "strict"
  let fast := args.contains "fast"
  let fastu := args.contains "fastu"
  let fastc := args.contains "fastc"
  for part in splitOn '\x1e' input.toList do
    let s := String.ofList part
    let result : Option String :=
      if fastu then (Fast.parseUnchecked s.toUTF8).map Json.render
      else if fastc then (Fast.parseChecked s.toUTF8).map Json.render
      else if fast then (Fast.parse s.toUTF8).map Json.render
      else if strict then (parse s).map Json.render
      else canonicalize s
    match result with
    | some t => IO.println t
    | none => IO.println "<REJECT>"
