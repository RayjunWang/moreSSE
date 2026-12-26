import Paper.TrackingRate

/-! # The tracking condition at every sufficiently large dyadic cutoff -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

theorem applicable {R : ℝ} {n : ℕ → ℕ} (h₀ : 0 < R) (hR : R < 1) (hn : Small n) :
    ∀ᶠ T in atTop, ∀ k : ℕ, 2^T = k+k → ∀ r : ℝ, 0 < r → r ≤ R →
      24*(scale r (n T)^16*r^k) ≤ 1 := by
  have hp : 1 < R⁻¹ := (one_lt_inv₀ h₀).mpr hR
  filter_upwards [overhead hR hn hp,Timing.long 1 0 0] with T g h k hk r hr hr'
  obtain ⟨l,hl,_,_,w⟩ := h
  have le : Timing.length T + 1 ≤ k := by omega
  rw [← mul_assoc]
  calc
    24*scale r (n T)^16*r^k ≤ (R⁻¹)^(Timing.length T+1)*r^k :=
      mul_le_mul_of_nonneg_right (g r hr') (by positivity)
    _ ≤ (R⁻¹)^k*R^k :=
      mul_le_mul (pow_le_pow_right₀ hp.le le) (pow_le_pow_left₀ hr.le hr' k)
        (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow,inv_mul_cancel₀ h₀.ne',one_pow]

theorem products (g : Rounding.Elementary k X) :
    PolynomialMatrix X.val ∧ X.val.det = 1 ∧ Near k X.val :=
  ⟨g.poly,g.vertex.dt,g.vertex.near⟩

end WilliamsSSE.Paper.Tracking
end
