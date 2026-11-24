/-
  Compile-time checks of the canonical form against the examples and edge cases
  from the JSON Canonical Form specification
  <https://gibson042.github.io/canonicaljson-spec/>.
-/
import LeanJson.Bytes
import LeanJson.Fast
import LeanJson.Canonicalize
import LeanJson.Parser
import LeanJson.Canon

open LeanJson

/-- The specification's example, re-expressed in this library's simplified
plain-decimal number format (no scientific notation for now). -/
def specExample : String :=
  "{\"-0\":0,\"-1\":-1,\"0.1\":0.1,\"1\":1,\"10.1\":10.1,\"emoji\":\"😃\"," ++
  "\"escape\":\"\\u001B\",\"whitespace\":\" \\t\\n\\r\"}"

-- The canonical text is accepted and reproduced exactly.
#guard (parse specExample).map Json.render = some specExample
-- The canonicaliser leaves canonical text unchanged.
#guard canonicalize specExample = some specExample

/-- The same document with insignificant whitespace and non-canonical spellings. -/
def specExampleInput : String :=
  " { \"whitespace\" : \" \\u0009\\u000a\\u000d\" ,\n" ++
  "   \"escape\" : \"\\u001b\" , \"emoji\" : \"\\uD83D\\uDE03\" ,\n" ++
  "   \"10.1\" : 10.10 , \"1\" : 1.0 ,\n" ++
  "   \"0.1\" : 0.10 , \"-1\" : -1.000 , \"-0\" : -0.0 } "

#guard canonicalize specExampleInput = some specExample

/-! ### Numbers -/

#guard canonicalize "1" = some "1"
#guard canonicalize "1.0" = some "1"
#guard canonicalize "-0" = some "0"
#guard canonicalize "-0.0" = some "0"
#guard canonicalize "0.0e10" = some "0"
#guard canonicalize "1e2" = some "100"
#guard canonicalize "1E+2" = some "100"
#guard canonicalize "100.0" = some "100"
#guard canonicalize "1.5" = some "1.5"
#guard canonicalize "15e-1" = some "1.5"
#guard canonicalize "0.1" = some "0.1"
#guard canonicalize "1.0E-1" = some "0.1"
#guard canonicalize "10.1" = some "10.1"
#guard canonicalize "0.001" = some "0.001"
#guard canonicalize "-2.5e-3" = some "-0.0025"
#guard canonicalize "1234500" = some "1234500"
#guard canonicalize "1.2345e6" = some "1234500"
#guard canonicalize "1e-7" = some "0.0000001"
#guard canonicalize "1e50" = some (String.ofList ('1' :: List.replicate 50 '0'))
#guard canonicalize "1e-50" = some (String.ofList ('0' :: '.' :: List.replicate 49 '0' ++ ['1']))
#guard canonicalize "1234567890123.5" = some "1234567890123.5"
#guard canonicalize "0.5e50" =
  some (String.ofList ('5' :: List.replicate 49 '0'))

-- native String input for string values (no lone surrogates involved)
#guard Json.render (Json.ofString "hi \"there\"") = "\"hi \\\"there\\\"\""
#guard Canon.render (Canon.ofString "😃") = "\"😃\""

-- native String input for numbers, exact (no binary float)
#guard (Num.ofDecimal "1.0").map Num.render = some "1"
#guard (Num.ofDecimal "0.1").map Num.render = some "0.1"
#guard (Num.ofDecimal "-12.50e2").map Num.render = some "-1250"
#guard (Num.ofDecimal "1000000000000000000000000000000.5").map Num.render =
  some "1000000000000000000000000000000.5"
#guard (Num.ofDecimal "nan").isNone

-- decimals are stored as `mantissa / 10 ^ scale`
#guard Json.render (.num (.dec 5 2)) = "0.05"
#guard Json.render (.num (.dec (-25) 4)) = "-0.0025"
#guard Json.render (.num (.dec 15 1)) = "1.5"
#guard (parse "0.05").map Json.render = some "0.05"

-- integers are plain `Int`s and render canonically
#guard Canon.render (Canon.int (-7)) = "-7"
#guard Json.render (.num (.int 0)) = "0"
#guard Json.render (.num (.int (-42))) = "-42"
#guard Json.render (.num (.int 100000)) = "100000"
#guard (parse "-42").map Json.render = some "-42"
#guard (parse (Json.render (.num (.int 123456789012345678901234567890)))).map Json.render =
  some "123456789012345678901234567890"

/-! ### Strings -/

#guard canonicalize "\"\\b\\t\\n\\f\\r\\\"\\\\\"" = some "\"\\b\\t\\n\\f\\r\\\"\\\\\""
#guard canonicalize "\"\\u0000\\u001f\\u001B\"" = some "\"\\u0000\\u001F\\u001B\""
#guard canonicalize "\"\\u0041\\u00e9\"" = some "\"Aé\""
#guard canonicalize "\"\\/\"" = some "\"/\""
#guard canonicalize "\"\\uD83D\\uDE03\"" = some "\"😃\""
-- lone surrogates are not representable in `String`: rejected
#guard canonicalize "\"\\uDEAD\"" = none
#guard canonicalize "\"\\ud800\"" = none
#guard canonicalize "\"\\udc00\"" = none
#guard canonicalize "\"𝄞\"" = some "\"𝄞\""

/-! ### Objects -/

#guard canonicalize "{\"b\":1,\"a\":2}" = some "{\"a\":2,\"b\":1}"
#guard canonicalize "{\"a\":1,\"a\":2}" = some "{\"a\":2}"
#guard canonicalize "{ \"a\" : { } , \"b\" : [ ] }" = some "{\"a\":{},\"b\":[]}"
#guard canonicalize "{\"-\":1,\"0\":2,\"A\":3,\"a\":4,\"é\":5}" =
  some "{\"-\":1,\"0\":2,\"A\":3,\"a\":4,\"é\":5}"

-- ordering is by code point, not by UTF-16 code unit: U+E000 < U+10000
#guard canonicalize "{\"\\uD800\\uDC00\":1,\"\\uE000\":2}" =
  some "{\"\uE000\":2,\"𐀀\":1}"

-- DEL is emitted raw
#guard canonicalize "\"\\u007F\"" = some "\"\u007F\""

/-! ### Rejections by the strict parser

The verified parser accepts *exactly* canonical texts; the canonicaliser above
is the front-end for arbitrary input. -/

#guard (parse " 1").isNone
#guard (parse "1.0").isNone
#guard (parse "{\"b\":1,\"a\":2}").isNone
#guard (parse "{\"a\":1,\"a\":2}").isNone
#guard (parse "\"\\u0041\"").isNone
#guard (parse "\"\\u0008\"").isNone
#guard (parse "\"\\uDEAD\"").isNone
#guard (parse "\"\\uD800\"").isNone
#guard (parse "\"\\uD83D\\uDE03\"").isNone
#guard (parse "\"😃\"").map Json.render = some "\"😃\""
#guard (parse "1.0E0").isNone
#guard (parse "1.0").isNone
#guard (parse "1.50").isNone
#guard (parse "01").isNone

/-! ### Canonicaliser round-trips through the verified parser -/

def checks (inputs : List String) : Bool :=
  inputs.all fun s =>
    match canonicalize s with
    | none => false
    | some t => (parse t).map Json.render == some t

#guard checks
  ["[1,2,3]", "{\"z\":null,\"a\":[true,false]}", "\" \\t\\n\\r \"",
   "0.0001", "-123.456e-7", "{\"k\":[{\"x\":1.5},{}]}",
   "[[[[[]]]]]"]

/-! ### Byte-array interface

The verified core is stated on `List Char`; these checks pin the `ByteArray`
boundary to it. -/

#guard Json.renderBytes (.num (.int 1)) = "1".toUTF8
#guard Json.renderBytes (Canon.ofString "😃").val = "\"😃\"".toUTF8
#guard (parseBytes "{\"a\":1}".toUTF8).map Json.render = some "{\"a\":1}"
#guard (parseBytes "[1,2.5,true,null]".toUTF8).map Json.renderBytes =
  some "[1,2.5,true,null]".toUTF8
#guard (Canon.parseBytes "{\"a\":1}".toUTF8).map Canon.renderBytes =
  some "{\"a\":1}".toUTF8

-- the strict parser is still strict through bytes
#guard (parseBytes "{\"a\": 1}".toUTF8).isNone
#guard (parseBytes "{\"b\":1,\"a\":2}".toUTF8).isNone
#guard (parseBytes "\"\\u0041\"".toUTF8).isNone

-- non-ASCII text travels as multi-byte UTF-8, and code-point key order is kept
#guard (parseBytes "\"😃é\"".toUTF8).map Json.renderBytes = some "\"😃é\"".toUTF8
#guard canonicalizeBytes "{\"é\":1,\"a\":2}".toUTF8 = some "{\"a\":2,\"é\":1}".toUTF8

-- bytes that are not valid UTF-8 are rejected at the boundary
#guard (parseBytes ([0x7B, 0xFF, 0x7D] : List UInt8).toByteArray).isNone
#guard (parseBytes ([0x22, 0xC3, 0x22] : List UInt8).toByteArray).isNone
#guard canonicalizeBytes ([0x22, 0x80, 0x22] : List UInt8).toByteArray = none

-- invalid UTF-8 and lone-surrogate escapes are different failures: `"\uD800"`
-- is plain ASCII (valid UTF-8) and is still rejected by the escape parser
#guard canonicalizeBytes "\"\\uD800\"".toUTF8 = none

-- the byte canonicaliser is byte-for-byte idempotent on the spec example
def specExampleBytes : ByteArray := (canonicalizeBytes specExampleInput.toUTF8).getD .empty

#guard specExampleBytes == specExample.toUTF8
#guard (parseBytes specExampleBytes).map Json.renderBytes = some specExampleBytes
#guard canonicalizeBytes specExampleBytes = some specExampleBytes

/-! ### Byte-level scanner (`LeanJson.Fast`)

`Fast.parse` scans a `ByteArray` with an index cursor and no `List Char`, then
re-checks its result with the verified `wfB` and byte rendering.  Acceptance is
therefore sound by theorem; these checks pin it to the reference parser, in
both directions, on adversarial input. -/

/-- The fast scanner and the reference byte parser agree on `s`. -/
def agreeBytes (s : String) : Bool :=
  let b := s.toUTF8
  let r := parseBytes b
  let f := Fast.parse b
  r.isSome == f.isSome &&
    match r, f with
    | some j, some k => j.renderBytes == k.renderBytes
    | none, none => true
    | _, _ => false

-- values and structures
#guard agreeBytes "null"
#guard agreeBytes "true"
#guard agreeBytes "false"
#guard agreeBytes "0"
#guard agreeBytes "[]"
#guard agreeBytes "{}"
#guard agreeBytes "[1,2.5,true,null,\"s\",{\"n\":0}]"
#guard agreeBytes "{\"a\":{},\"b\":[]}"
#guard agreeBytes "[[[[[]]]]]"
#guard agreeBytes "{\"é\":1,\"a\":2}"
#guard agreeBytes "\"😃é\""
#guard agreeBytes specExample

-- numbers: canonical spellings accepted, everything else rejected by both
#guard agreeBytes "123456789012345678901234567890"
#guard agreeBytes "-0.0025"
#guard agreeBytes "0.05"
#guard agreeBytes "10.1"
#guard agreeBytes "-0"
#guard agreeBytes "01"
#guard agreeBytes "1.0"
#guard agreeBytes "1.50"
#guard agreeBytes "1."
#guard agreeBytes "1e5"
#guard agreeBytes "+1"
#guard agreeBytes "--1"

-- strings: canonical escapes accepted, non-canonical rejected
#guard agreeBytes "\"\\b\\t\\n\\f\\r\\\"\\\\\""
#guard agreeBytes "\"\\u0000\\u001F\""
#guard agreeBytes "\"\\u0008\""
#guard agreeBytes "\"\\u001f\""
#guard agreeBytes "\"\\uD800\""
#guard agreeBytes "\"\\uD83D\\uDE03\""
#guard agreeBytes "\"\\u0041\""
#guard agreeBytes "\"\\u007F\""
#guard agreeBytes "\"\u007F\""
#guard agreeBytes "\"\\/\""

-- structure: separators and whitespace
#guard agreeBytes "[1,2,]"
#guard agreeBytes "[,1]"
#guard agreeBytes "{\"a\":1,}"
#guard agreeBytes "{\"a\"}"
#guard agreeBytes "{\"a\" 1}"
#guard agreeBytes " 1"
#guard agreeBytes "1 "
#guard agreeBytes "{\"b\":1,\"a\":2}"
#guard agreeBytes "{\"a\":1,\"a\":2}"

-- invalid UTF-8 is rejected by both byte entry points
#guard (Fast.parse ([0x22, 0xFF, 0x22] : List UInt8).toByteArray).isNone
#guard (Fast.parse ([0x22, 0xC3, 0x22] : List UInt8).toByteArray).isNone
#guard (Fast.parseUnchecked ([0x7B, 0x7D] : List UInt8).toByteArray).isSome

-- `Fast.parseString` is the `String` entry point and agrees with the reference
#guard (Fast.parseString specExample).map Json.render = some specExample
#guard (Fast.parseString "{\"a\": 1}").isNone
#guard (Fast.parseString "{\"b\":1,\"a\":2}").isNone
#guard (Fast.parseString "1.0").isNone
#guard (Fast.parseString "{\"a\":1}").map Json.render = some "{\"a\":1}"

-- the fast path reproduces the reference rendering byte for byte
#guard (Fast.parse specExample.toUTF8).map Json.renderBytes = some specExample.toUTF8
#guard (Fast.render (Json.obj []) == "{}")
#guard (Fast.render (Json.arr [Json.null, Json.bool true])).toUTF8 = "[null,true]".toUTF8

/-- The scanner without the canonicality check must still accept every
canonical text: `parse`'s fallback would otherwise hide scanner gaps. -/
def agreeCanonical (s : String) : Bool :=
  let b := s.toUTF8
  match parseBytes b, Fast.parseUnchecked b with
  | some j, some k => j.renderBytes == k.renderBytes
  | none, none => true
  | _, _ => false

#guard agreeCanonical "null"
#guard agreeCanonical "{}"
#guard agreeCanonical "[]"
#guard agreeCanonical "[1,2.5,true,null,\"s\",{\"n\":0}]"
#guard agreeCanonical specExample
#guard agreeCanonical "{\"a\":2,\"é\":1}"
#guard agreeCanonical "\"😃é\""
#guard agreeCanonical "123456789012345678901234567890"
#guard agreeCanonical "-0.0025"
#guard agreeCanonical "0.05"
#guard agreeCanonical "10.1"
#guard agreeCanonical "\"\\b\\t\\n\\f\\r\\\"\\\\\""
#guard agreeCanonical "\"\\u0000\\u001F\""

-- the scanner validates strings itself (no whole-input pass) and stays total
#guard (Fast.parseUnchecked ([0x22, 0xFF, 0x22] : List UInt8).toByteArray).isNone
#guard (Fast.parseUnchecked ([0x22, 0xC3, 0x22] : List UInt8).toByteArray).isNone
#guard (Fast.parseUnchecked ([0x22, 0x80, 0x22] : List UInt8).toByteArray).isNone

-- fast number rendering handles the decimal insertion points
#guard Fast.render (Json.num (.int (-42))) == "-42"
#guard Fast.render (Json.num (.dec 5 2)) == "0.05"
#guard Fast.render (Json.num (.dec (-25) 4)) == "-0.0025"
#guard Fast.render (Json.num (.dec 15 1)) == "1.5"
#guard Fast.render (Json.num (.int 123456789012345678901234567890)) =
  "123456789012345678901234567890"
#guard Fast.render (Json.num (.dec 1 50)) =
  "0." ++ String.ofList (List.replicate 49 '0') ++ "1"

-- the complete scanner uses the fast path and the verified fallback
#guard (Fast.scan specExample.toUTF8).map Json.renderBytes = some specExample.toUTF8
#guard (Fast.scan "{\"b\":1,\"a\":2}".toUTF8).isNone
#guard (Fast.scanFast specExample.toUTF8).isSome

-- scanner edge cases: renderer output, then the raw engine, for the constructs
-- that are easiest to get wrong (escaped code points, scale > mantissa)
#guard agreeCanonical (Fast.render (Json.str (String.ofList ((List.range 32).map Char.ofNat))))
#guard agreeCanonical (Fast.render (Json.str "😃é\x7F\x0B"))
#guard agreeCanonical (Fast.render (Json.num (.dec 5 7)))
#guard agreeCanonical (Fast.render (Json.num (.dec (-5) 31)))
#guard agreeCanonical (Fast.render (Json.num (.dec 123456789012345678901234567891 5)))
#guard agreeCanonical (Fast.render (Json.arr [Json.arr [Json.arr [Json.null]]]))
#guard agreeCanonical (Fast.render (Json.obj [.mk "" (Json.obj [.mk "k" (Json.arr [])])]))

/-- The fallback-free checked path agrees with `parse` everywhere: both accept a
canonical text with the same value, and both reject anything else. -/
def agreeChecked (s : String) : Bool :=
  let b := s.toUTF8
  match Fast.parse b, Fast.parseChecked b with
  | some j, some k => j.renderBytes == k.renderBytes && j.renderBytes == b
  | none, none => true
  | _, _ => false

#guard (Fast.parseChecked specExample.toUTF8).isSome
#guard (Fast.parseChecked "{}".toUTF8).isSome
-- non-canonical input: the fallback-free path rejects it without a second parse
#guard (Fast.parseChecked "{\"b\":1,\"a\":2}".toUTF8).isNone
#guard (Fast.parseChecked "1.0".toUTF8).isNone
#guard (Fast.parseChecked "[1,2,]".toUTF8).isNone
-- and it stays total and rejects invalid UTF-8 in strings
#guard (Fast.parseChecked ([0x22, 0xFF, 0x22] : List UInt8).toByteArray).isNone
#guard agreeChecked "null"
#guard agreeChecked "{}"
#guard agreeChecked "[1,2.5,true,null,\"s\",{\"n\":0}]"
#guard agreeChecked specExample
#guard agreeChecked "\"\\u0000\\u001F\""
#guard agreeChecked "-0.0025"
#guard agreeChecked "{\"b\":1,\"a\":2}"
#guard agreeChecked "1.0"
#guard agreeChecked "\"\\uD800\""
#guard agreeChecked ""
