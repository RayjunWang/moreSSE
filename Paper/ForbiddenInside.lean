import Paper.ForbiddenAll

/-! # Evaluation at the interior point before clearing the linear factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)
open Side
variable {w : Rounding.S}

theorem inside_inverse (e : (1-(z:S))*w = 1) (p : AtRoot k h) :
    Inside h w := by
  have hp := p.pos
  have t : 0 < 1 - 2*h := by have q := p.le; unfold r at q; linarith
  refine ⟨1/(1-2*h),?_⟩
  intro m
  have eq : Rounding.norm h m w = ∑ i ∈ Finset.range (m+1), (2*h)^i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [entry,inverse_coeff e,abs_of_nonneg (by positivity),mul_pow]
  rw [eq,le_div_iff₀ t]
  have u := geom_sum_mul (2*h) (m+1)
  linarith [show 0 ≤ (2*h)^(m+1) by positivity]

theorem inside_matrix (s : Side k) (g : Data k) (e : (1-(z:S))*w = 1)
    (p : AtRoot k h) (i j : I) : Inside h (Mx s w i j) := by
  have q := (s.valid g).1
  have a : IP (s.D i j) := q (some i) (some j)
  have l : IP (-s.L i) := q (some i) none
  have t : IP (-O k j) := q none (some j)
  rw [Mx,schur,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  rw [← neg_mul_neg (s.L i)]
  have z := p.pos.le
  exact (poly_inside z a).sub z ((inside_inverse e p).mul z
    ((poly_inside z l).mul z (poly_inside z t)))

theorem AtRoot.unscaled (p : AtRoot k h) (g : Data k) (e : (1-(z:S))*w = 1) :
    cov (h^k) ᵥ* Spec h (Mx (target g) w) = 0 := by
  have u := p.null g
  have l : 1-(z:S) = divisor r := by
    rw [← one_minus,d,Polynomial.coe_sub,Polynomial.coe_one]
  rw [core,← clear_graph e,l] at u
  change cov (h^k) ᵥ* Spec h (divisor r • Mx (target g) w) = 0 at u
  rw [spec_smul p.pos.le le_rfl (divisor_inside p.pos.le _) (inside_matrix (target g) g e p),
    vecMul_smul,divisor_eval,show r⁻¹=2 by norm_num [r]] at u
  have t : 0 < 1-2*h := by have q := p.le; unfold r at q; linarith
  exact (smul_eq_zero.mp u).resolve_left t.ne'

end WilliamsSSE.Paper.Forbidden
end
