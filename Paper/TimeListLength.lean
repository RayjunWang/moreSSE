import Paper.TimePrescription
import Paper.TimeReport
import Paper.TimeOrbitSize

/-! # A lower bound for every packed list, including the empty list -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Length
open Matrix Williams.PositiveDelay
open Machine.Binary
open ShortLag (digits)
open Finset
variable {m n k l : ℕ}

theorem mono (u : m ≤ n) : digits m ≤ digits n :=
  Nat.succ_le_succ (Nat.log_mono_right u)

theorem pair_left (i j : ℕ) : digits i ≤ digits (Nat.pair i j) :=
  mono (Nat.left_le_pair i j)

theorem pair_right (i j : ℕ) : digits j ≤ digits (Nat.pair i j) :=
  mono (Nat.right_le_pair i j)

theorem push_low (x t : ℕ) : 2^digits x * (t+1) ≤ push x t := by
  unfold push
  apply Nat.mul_le_mul_left
  have e : t ≤ 2^digits x * t := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem encode_low (v : Fin m → ℕ) (t : ℕ) :
    2^(∑ i, digits (v i)) * (t+1) ≤ encode v t + 1 := by
  induction m with
  | zero => simp [encode]
  | succ m ih =>
    rw [Fin.sum_univ_succ,pow_add,mul_assoc,encode]
    refine (Nat.mul_le_mul_left _ (ih (Fin.tail v))).trans ?_
    exact (push_low _ _).trans (Nat.le_succ _)

theorem exp_low (p : 2^m ≤ n+1) : m ≤ digits n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact p.trans (fits _)

theorem list_low (v : Fin m → ℕ) :
    ∑ i, digits (v i) ≤ digits (encode v 0) :=
  exp_low (by simpa only [zero_add,mul_one] using encode_low v 0)

end WilliamsSSE.Paper.Fast.Length
end
