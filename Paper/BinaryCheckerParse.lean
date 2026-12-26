import Paper.BinaryCheckerMatrix

/-!
# Validating the end marker, every field and the leading length
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

def parse (w : List Bool) : Option (Code × Code) :=
  if w.head? = some true then
    let y := evalBits w
    match matrix w.length (step y).2 with
    | none => none
    | some u =>
      match matrix w.length u.2 with
      | none => none
      | some v =>
        if v.2 = 1 ∧ pack (u.1,v.1) = y then some (u.1,v.1) else none
  else none

theorem parse_code (A B : WilliamsSSE.Square) :
    parse (stream (Binary.code (A,B))) = some (records (A,B)) := by
  have b := field_limit (A,B)
  have e := canonical_code (A,B)
  have f := e.2
  rw [read_code,(stream_word _).1] at f
  rw [parse,if_pos e.1,(stream_word _).1]
  have q : Binary.tail (Binary.code (A,B)) = Binary.write A (Binary.write B 1) :=
    Binary.tail_push _ _
  simp only [step_eq]
  rw [q,matrix_write A _ _ ((Nat.le_add_right _ _).trans b)]
  dsimp only
  rw [matrix_write B _ _ ((Nat.le_add_left _ _).trans b)]
  dsimp only
  rw [pack_eq]
  exact if_pos ⟨rfl,f⟩

theorem image {w : List Bool} {p : Code × Code} (h : parse w = some p) :
    stream (input p) = w := by
  unfold parse at h
  split at h
  next he =>
    obtain ⟨x,_,rfl⟩ := Language.from_bits he
    dsimp only at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    next a =>
      obtain rfl := Option.some.inj h
      exact congrArg stream ((pack_eq _).symm.trans (a.2.trans (stream_word _).1))
    contradiction
  contradiction

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
