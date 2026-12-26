import Paper.ForbiddenDeterminant

/-! # The polynomial factor after removing the simple root -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

def reduced (k : ℕ) (h : ℝ) : P := 1 + C (1-2*h) * (geom h⁻¹ (2*k)-1)

theorem AtRoot.factor_high (e : AtRoot k h) :
    C (1-2*h) * series h⁻¹ ^ (2*k) = C (3*δ)*z^(2*k) := by
  rw [series_pow,z_pow,← mul_assoc,← mul_assoc,← map_mul,← map_mul,e.eq,
    mul_assoc,← mul_pow,mul_inv_cancel_right₀ e.pos.ne']

theorem AtRoot.line (e : AtRoot k h) :
    (1 - C (1-2*h)) * series h⁻¹ = z := by
  rw [← map_one C,← map_sub,sub_sub_cancel,series,← mul_assoc,
    ← map_mul,mul_inv_cancel_right₀ e.pos.ne']
  rfl

theorem AtRoot.factor (e : AtRoot k h) :
    χ k = (1-series h⁻¹) * reduced k h := by
  rw [χ,d,reduced,← e.factor_high]
  have q := geom_mul h⁻¹ (2*k)
  linear_combination e.line - C (1-2*h) * q

theorem AtRoot.piece (e : AtRoot k h) (g : Data k) (hn : n ≤ 2*k) :
    Fits (C (1-2*h)*series h⁻¹ ^ n) (9*δ) := by
  have c : 0 ≤ 1-2*h := by have t := e.le; unfold r at t; linarith
  have h₀ := e.pos
  have le : 1 ≤ h⁻¹*R := by
    rw [le_inv_mul_iff₀ h₀,mul_one]
    exact (e.le.trans hrR).le
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ le hn) c
  have w : (1-2*h)*(h⁻¹*R)^(2*k) = 3*δ*(2*R)^(2*k) := by
    rw [e.eq,mul_assoc,← mul_pow,← mul_assoc,mul_inv_cancel_right₀ h₀.ne']
  have y : 3*δ*(2*R)^(2*k) ≤ 9*δ := by
    have t := mul_le_mul_of_nonneg_left g.wide.le (by have := dp; positivity : 0 ≤ 3*δ)
    linarith
  rw [series_pow]
  apply ((Fits.const c).mul ((Fits.const (by positivity : 0 ≤ h⁻¹^n)).mul
    (Fits.power n))).relax
  rw [← mul_pow]
  exact l.trans (w.le.trans y)

end WilliamsSSE.Paper.Forbidden
end
