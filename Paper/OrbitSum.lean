import Paper.OrbitMass

/-! # Averaging over a block of spacings controls the whole initial interval -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}


def horizon (d N R : ℕ) := d*(N+R)

theorem column (x : Seq) (p : i < N) (q : j < d) (R : ℕ) :
    (∑ t ∈ range R, sample x i (N+1+t) j) ≤ mass x N (horizon d N R) := by
  apply window (f:=fun t => i + (j+1)*(N+1+t))
  · intro t _
    rw [Nat.succ_mul j]
    omega
  · intro t rt
    exact Nat.add_lt_add_of_lt_of_le p (Nat.mul_le_mul q (by omega))
  · intro s t e
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j) (Nat.add_left_cancel e))

theorem rectangle (x : Seq) (p : i < N) (d R : ℕ) :
    (∑ t ∈ range R, block x i (N+1+t) d) ≤ d * mass x N (horizon d N R) := by
  unfold block
  rw [sum_comm]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range d) (fun j hj => column x p (mem_range.mp hj) R)

def multiplier (d : ℕ) : ℝ := ((2:ℝ)^d-1)*d

theorem by_spacings (p : Kills l y) (h : Large l) (r : i < N) (R : ℕ) :
    R * ‖y i‖ ≤ multiplier l.length * mass y N (horizon l.length N R) := by
  have t := sum_le_sum (s:=range R) (fun j _ => unsteady p h i (N+1+j))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at t
  rw [multiplier,mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (rectangle y r _ _)
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))

theorem averaged (p : Kills l y) (h : Large l) (N R : ℕ) :
    R * mass y 0 N ≤ N * multiplier l.length * mass y N (horizon l.length N R) := by
  have t := sum_le_sum (s:=range N) (fun i r => by_spacings p h (mem_range.mp r) R)
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,← mul_assoc] at t
  simpa only [mass,zero_add] using t

end WilliamsSSE.Paper.Orbit
end
