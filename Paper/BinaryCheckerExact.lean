import Paper.BinaryCheckerParse

/-!
# The executable parser realizes the primitive recursive decoder
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

theorem parse_eq (w : List Bool) : parse w = unpack w := by
  cases h : parse w with
  | none =>
    by_cases e : Canonical w
    · have u := parse_code (decode (readPair w).1) (decode (readPair w).2)
      rw [show stream (Binary.code (decode (readPair w).1,decode (readPair w).2)) = w from
        e.rebuild,h] at u
      contradiction
    rw [unpack,if_neg e]
  | some p =>
    have r : stream (Binary.code (decode p.1,decode p.2)) = w := image h
    have u := parse_code (decode p.1) (decode p.2)
    rw [r,h] at u
    exact u.trans (r ▸ (unpack_code (decode p.1,decode p.2)).symm)

theorem primitive : Primrec parse := unpack_primitive.of_eq (fun w => (parse_eq w).symm)

theorem round_trip (p : Code × Code) :
    parse (bits p) = some (records (decode p.1,decode p.2)) := by
  rw [bits_eq,parse_code]

theorem rejects (w : List Bool) : parse w = none ↔ ¬Canonical w := by
  rw [parse_eq,unpack]
  split <;> simp_all

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
