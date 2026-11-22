/-
  Command-line canonicaliser, compatible with the validation harness of
  <https://github.com/gibson042/canonicaljson-spec>: it reads one JSON document
  from its first argument, writes its canonical form to stdout, and exits with
  status 0 on success.
-/
import LeanJson

open LeanJson

def main (args : List String) : IO UInt32 := do
  match args with
  | [arg] =>
      match canonicalize arg with
      | some t =>
          IO.println t
          return 0
      | none => return 1
  | _ =>
      IO.eprintln "usage: canonicaljson <json-document>"
      return 1
