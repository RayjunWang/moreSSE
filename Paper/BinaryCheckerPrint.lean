import Paper.BoundedAgreement

/-!
# Executing the pair encoding on ordinary matrix lists
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

def lengthOf (A : Code) : ℕ := digits A.1 + ((entries A).map digits).sum

def put (A : Code) (t : ℕ) := Binary.push A.1 ((entries A).foldr Binary.push t)

def pack (p : Code × Code) :=
  Binary.push (lengthOf p.1 + lengthOf p.2) (put p.1 (put p.2 1))

def bits (p : Code × Code) : List Bool := stream (pack p)

theorem put_eq (A : Code) (t : ℕ) :
    put A t = Binary.write (decode A) t := by
  rw [put,entries_eq,← encode_eq]
  rfl

theorem pack_eq (p : Code × Code) : pack p = input p := by
  simp only [pack,lengthOf,← size_eq,put_eq]
  rfl

theorem bits_eq (p : Code × Code) :
    bits p = stream (Binary.code (decode p.1,decode p.2)) := by
  rw [bits,pack_eq]
  rfl

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
