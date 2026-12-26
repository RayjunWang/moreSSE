import Paper.HashVariance
import Mathlib.Analysis.Complex.Exponential

/-! # A rational product bound for the lower tail of independent sums -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable [Nonempty X]

theorem exp_lower (z c : ℝ) (a : |z| ≤ c) (b : c ≤ 1/2) :
    Real.exp (z-2*c^2) ≤ 1+z := by
  have m := abs_le.mp a
  have t : 0 ≤ 1+z := by linarith
  have u : z^2 ≤ c^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a _
  have p : 1 ≤ (1+z) * (-(z-2*c^2)+1) := by
    nlinarith [mul_nonneg (show 0 ≤ 1+2*z by linarith) (sq_nonneg c)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-(z-2*c^2)))
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  exact p.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) t)

theorem product_lower (z : J → ℚ) (c : ℚ) (a : ∀ j, |z j| ≤ c) (b : c ≤ 1/2)
    (p : (t:ℚ) ≤ ∑ j, (z j - 2*c^2)) :
    (2:ℚ)^t ≤ ∏ j, (1+z j) := by
  have pa : (t:ℝ) ≤ ∑ j, ((z j:ℝ) - 2*(c:ℝ)^2) := by exact_mod_cast p
  have h (j : J) := exp_lower (z j) c (by exact_mod_cast a j) (by simpa using (Rat.cast_le (K:=ℝ)).mpr b)
  have q : (2:ℝ)^t ≤ ∏ j, (1+(z j:ℝ)) := by
    calc
      _ ≤ Real.exp 1 ^ t := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) _
      _ = Real.exp t := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr pa).trans (by
        rw [Real.exp_sum]
        exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun j _ => h j))
  exact_mod_cast q

theorem product_tail [DecidableEq J] (z : X → ℚ) (g : (J → X) → Prop) (c : ℚ)
    (a : ∀ x, |z x| ≤ c) (b : c ≤ 1/2) (m : avg z = 0)
    (p : ∀ x, g x → (t:ℚ) ≤ ∑ j, (z (x j) - 2*c^2)) :
    mass g ≤ 1/(2:ℚ)^t := by
  have h (x : J → X) : hit (g x) * (2:ℚ)^t ≤ ∏ j, (1+z (x j)) := by
    by_cases w : g x
    · rw [hit_pos w,one_mul]
      exact product_lower (fun j => z (x j)) c (fun j => a _) b (p x w)
    rw [hit_neg w,zero_mul]
    apply prod_nonneg
    intro j _
    have f := (abs_le.mp (a (x j))).1
    linarith
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^t)).mpr
  have q := avg_le h
  rw [right_avg,avg_factor (fun _ : J => fun x => 1+z x)] at q
  simpa only [avg_add,avg_const,m,add_zero,prod_const_one,mass] using q

end SSEID.Hill
end
