import Paper.PeriodExcess

/-!
# An integer comparison for the contribution of shorter periods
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

open Finset Williams.Components
variable {a a₀ p N : ℕ}

theorem window (e : a = d / (2*p)) {j : ℕ} (hj : j+j ≤ d) :
    j + a*p ≤ d := by
  subst a
  have q := Nat.div_mul_le_self d (2*p)
  rw [show d / (2*p) * (2*p) = 2 * (d / (2*p) * p) by ring] at q
  omega

theorem mass_lower [Nonempty (Fin m)] (h : Double A p) (hp : 0 < p)
    (e : a = d/(2*p)) (ha : 0 < a) : 2^a ≤ trace (A^d) := by
  have h₀ : 1 ≤ trace (A^0) := by
    rw [pow_zero,Matrix.trace_one]
    rw [Nat.cast_id]
    exact Fintype.card_pos
  have t := Growth.geometric h hp 0 a ha (window e (Nat.zero_le _))
  exact le_trans (by simpa only [mul_one] using Nat.mul_le_mul_left (2^a) h₀) t

theorem excess_integer (h : Double A p) (hp : 0 < p) (hd : 0 < d)
    (e : a = d/(2*p)) (ha : 0 < a) : 2^a * excess A d ≤ d/2 * trace (A^d) := by
  rw [excess,mul_sum]
  calc
    _ ≤ ∑ _j ∈ d.properDivisors, trace (A^d) := by
      refine sum_le_sum fun j hj => ?_
      exact le_trans (Nat.mul_le_mul_left _ (small_count A j (Nat.pos_of_mem_properDivisors hj)))
        (Growth.geometric h hp j a ha (window e (Growth.short hd hj)))
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (divisor_card hd)

theorem growth_from (u : (a₀+1)*p ≤ 2^a₀) (e : a₀ ≤ a) : (a+1)*p ≤ 2^a := by
  induction a,e using Nat.le_induction with
  | base => exact u
  | succ a _ ih =>
    rw [pow_succ]
    have v := Nat.mul_le_mul_right p (by omega : a+1+1 ≤ 2*(a+1))
    rw [mul_assoc] at v
    omega

end WilliamsSSE.Paper.PeriodEstimate
end
