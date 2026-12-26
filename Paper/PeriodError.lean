import Paper.PeriodExcess
import Mathlib.Algebra.Field.GeomSum

/-!
# An explicit geometric error for the least-period term
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}
variable {s : ℝ}

def error (m : ℕ) (r : ℝ) := (m : ℝ) * (1 + r/(r-1))

theorem half_power (hr : 1 < r) (hs : Real.sqrt r < s) (d : ℕ) :
    r^(d/2) ≤ s^d := by
  have hr' : 0 < r := zero_lt_one.trans hr
  have q : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr.le
  calc
    _ = (Real.sqrt r)^(2*(d/2)) := by rw [pow_mul,Real.sq_sqrt hr'.le]
    _ ≤ (Real.sqrt r)^d := pow_le_pow_right₀ q (by omega)
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs.le _

theorem geometric_error (hr : 1 < r) (hs : Real.sqrt r < s) (d : ℕ) :
    ∑ j ∈ Finset.range (d/2+1), r^j ≤ r/(r-1) * s^d := by
  rw [geom_sum_eq hr.ne',div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  rw [pow_succ']
  exact le_trans (sub_le_self _ zero_le_one) (mul_le_mul_of_nonneg_left
    (half_power hr hs d) (zero_le_one.trans hr.le))

theorem orbit_estimate (h : PerronPair A r v w) (hr : 1 < r) (e : Radius A r s)
    (d : ℕ) [NeZero d] :
    |(d : ℝ) * (orbitCount A d : ℝ) - r^d| ≤ error m r * s^d := by
  have hd := NeZero.pos d
  have t := trace_estimate h hd e
  have x := le_trans (excess_cap h hd) (mul_le_mul_of_nonneg_left
    (geometric_error hr e.above d) (Nat.cast_nonneg _))
  have l : (↑(trace (A^d)) : ℝ) - r^d - (excess A d : ℝ) =
      (d : ℝ) * orbitCount A d - r^d := by
    rw [orbit_identity,Nat.cast_add,Nat.cast_mul]; ring
  rw [← l]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg (excess A d) : (0 : ℝ) ≤ _)]
  refine (add_le_add t x).trans_eq ?_
  unfold error
  ring

end WilliamsSSE.Paper.PeriodEstimate
end
