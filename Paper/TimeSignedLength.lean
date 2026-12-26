import Paper.TimeListLength

/-! # Length of a list of signed entries or rows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Length
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
open Finset
variable {m n k l : ℕ}

theorem sign_low (z : ℤ) : digits z.natAbs ≤ digits (number z) := by
  apply mono
  unfold number
  have h := Nat.left_le_pair z.toNat (-z).toNat
  have q := Nat.right_le_pair z.toNat (-z).toNat
  omega

theorem column_low (z : Fin k → ℤ) : vectorSize z ≤ digits (vector z) :=
  (sum_le_sum (s:=univ) (fun i _ => sign_low (z i))).trans
    (list_low (fun i => number (z i)))

theorem matrix_low (M : Pivot.Z m n) : matrixSize M ≤ digits (buffer M) :=
  (sum_le_sum (s:=univ) (fun i _ => column_low (M i))).trans
    (list_low (fun i => vector (M i)))

theorem orbit_low (x : OrbitInput) : orbitSize x ≤ digits (orbitCode x) := by
  apply exp_low
  unfold orbitSize orbitCode
  rw [pow_add]
  have v := encode_low (fun i => number (x.2 i)) 0
  rw [zero_add,mul_one] at v
  have l := sum_le_sum (s:=univ) (fun i _ => sign_low (x.2 i))
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) l).trans v)).trans
    ((write_bounds x.1 _).1.trans (Nat.le_succ _))

theorem triple_low (x : Triple) : tripleSize x ≤ digits (tripleCode x) := by
  apply exp_low
  unfold tripleSize tripleCode
  rw [pow_add,pow_add,mul_assoc]
  have v := encode_low (fun i => vector (x.2.2 i)) 0
  rw [zero_add,mul_one] at v
  have l := sum_le_sum (s:=univ) (fun i _ => column_low (x.2.2 i))
  have e := (Nat.mul_le_mul_left (2^ShortLag.size x.2.1)
    ((Nat.pow_le_pow_right (by decide) l).trans v)).trans (write_bounds x.2.1 _).1
  exact (Nat.mul_le_mul_left _ e).trans ((write_bounds x.1 _).1.trans (Nat.le_succ _))

end WilliamsSSE.Paper.Fast.Length
end
