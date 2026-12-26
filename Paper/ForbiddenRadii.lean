import Paper.ForbiddenParameters

/-! # Elementary estimates at the enlarged radius -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}

theorem eighth (q : ℕ) (hq : (q:ℝ)*8 = b) : (1+1/b)^q ≤ 8/7 := by
  have l : (7/8:ℝ) ≤ (1+ -(1/b))^q := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num [b] : (-2:ℝ) ≤ -(1/b)) q)
    norm_num [b] at hq ⊢
    linarith
  have g : ((1+1/b)*(1+ -(1/b)))^q ≤ 1 :=
    pow_le_one₀ (by norm_num [b]) (by norm_num [b])
  rw [mul_pow] at g
  have e := mul_le_mul_of_nonneg_left l (pow_nonneg (by norm_num [b] : 0 ≤ 1+1/b) q)
  linarith

theorem stretch : (2*R)^(2*depth) < 3 := by
  have h := eighth 8192 (by norm_num [b])
  rw [show 2*R=1+1/b by norm_num [R,r,b], show 2*depth=8192*8 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by norm_num [b]) h 8).trans_lt (by norm_num)

theorem reverse_stretch : (r/R)^(32*(2*depth)) ≤ (1/2:ℝ)^32 := by
  have l : 2 ≤ (1+1/b)^(2*depth) := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num [b] : (-2:ℝ) ≤ 1/b) _)
    rw [match_b]
    norm_num [b]
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) l
  rw [Nat.mul_comm,pow_mul,show r/R=1/(1+1/b) by norm_num [R,r,b],one_div_pow]
  exact pow_le_pow_left₀ (by have := bp; positivity) inv _

end WilliamsSSE.Paper.Forbidden
end
