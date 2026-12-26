import Paper.BinaryCheckerRead

/-!
# Bounding tentative matrix sizes before reading entries
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

/-- Reject before reading an impossible number of entries. -/
def matrix (cap z : ℕ) : Option (Code × ℕ) :=
  let b := step z
  if b.1*b.1 ≤ cap then
    let t := scan (b.1*b.1) b.2
    some ((b.1,t.1),t.2)
  else none

theorem matrix_eq (cap z : ℕ) :
    matrix cap z =
    if Binary.head z * Binary.head z ≤ cap then
      some (BoundedRun.record (Binary.Format.parsed z),Binary.Format.rest z)
    else none := by
  simp only [matrix,step_eq,scan_eq,BoundedRun.record,Binary.Format.stream_parsed]
  rfl

theorem matrix_write (A : WilliamsSSE.Square) (cap z : ℕ)
    (h : A.1*A.1 ≤ cap) :
    matrix cap (Binary.write A z) = some (BoundedRun.record A,z) := by
  rw [matrix_eq,Binary.order,if_pos h,(Binary.Format.parsed_written A z).1,
    (Binary.Format.parsed_written A z).2]

theorem slots (A : WilliamsSSE.Square) : A.1*A.1 ≤ ShortLag.size A := by
  have f (i : Fin A.1) : A.1 ≤ ∑ j, digits (A.2 i j) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => 1)
      (g:=fun j => digits (A.2 i j)) (fun _ _ => Nat.succ_pos _)
  apply le_trans _ (Nat.le_add_left _ _)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f i)

theorem field_limit (u : Binary.Instances) :
    u.1.1*u.1.1 + u.2.1*u.2.1 ≤ (stream (Binary.code u)).length := by
  have h := (Binary.bounds u).1
  rw [stream_length (Nat.ne_of_gt ((by positivity : 0 < 2^Binary.size u).trans_le h))]
  apply (Nat.add_le_add (slots u.1) (slots u.2)).trans
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans_lt (Binary.fits _)))

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
