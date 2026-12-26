import Paper.ForbiddenRadii

/-! # The cut-off window and the last prefix test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}

theorem theta_eq : θ = r^576 := by
  rw [show (576:ℕ) = 512+64 by decide,pow_add]
  unfold θ δ
  rw [div_eq_mul_one_div]
  congr 1
  norm_num [r,b]

theorem numeric : Window r b θ depth 3 := by
  refine ⟨rp,rlt,by decide,by norm_num [b],by norm_num [b],by norm_num [b,depth],
    by norm_num [Numerical.scale,b,r],by rw [theta_eq]; exact pow_pos rp _,?_,?_⟩
  · rw [theta_eq,show b^24 = (r^384)⁻¹ by
      rw [b,← pow_mul,← inv_pow,show r⁻¹=(2:ℝ) by norm_num [r]],
      inv_mul_le_iff₀ (pow_pos rp _),mul_one]
    exact pow_le_pow_of_le_one rp.le rlt.le (by decide)
  · rw [theta_eq,← pow_mul]
    exact pow_le_pow_of_le_one rp.le rlt.le (by decide)

theorem after_prefix :
    lowMargin b θ + (r/R)^(32*(2*depth))*topError b θ ≤ δ/2 := by
  rw [margin,small]
  have hh := mul_le_mul_of_nonneg_right reverse_stretch (mul_nonneg bp.le dp.le)
  apply le_trans (add_le_add le_rfl hh)
  norm_num [b]
  linarith [dp]

theorem middle : lowMargin b θ ≤ δ/4 := by
  rw [small]
  norm_num [b]
  linarith [dp]

theorem top : 2*δ ≤ topError b θ := by
  rw [margin]
  exact mul_le_mul_of_nonneg_right (by norm_num [b]) dp.le

/-- All subsequent formulae use an abstract depth, to keep high powers
as monomials throughout the algebraic verification. -/
structure Data (k : ℕ) : Prop where
  large : 512 ≤ k
  exact : ((2*k:ℕ):ℝ) = b
  wide : (2*R)^(2*k) < 3
  gap : lowMargin b θ + (r/R)^(32*(2*k))*topError b θ ≤ δ/2
  window : Window r b θ k 3

theorem data : Data depth := ⟨at_least,match_b,stretch,after_prefix,numeric⟩

theorem Data.pos (g : Data k) : 0 < k := g.window.hk

theorem Data.pow (g : Data k) : R^(2*k) ≤ 3*r^(2*k) := by
  calc
    _ = (2*R)^(2*k)*r^(2*k) := by rw [← mul_pow,show 2*R*r=R by unfold r; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right g.wide.le (pow_nonneg rp.le _)

end WilliamsSSE.Paper.Forbidden
end
