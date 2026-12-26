import Paper.ForbiddenResidual

/-! # The initial null line after clearing the pole -/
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

def core (s : Side k) : M := Crossing.cleared (z:S) s.D s.L (O k)

theorem core_at (g : Data k) (i j : I) :
    core (source g) i j = ((d*(1:PM) i j-z^N*C δ:P):S) := by
  obtain ⟨w,p⟩ := pole
  have h := cleared_return (source g) p.inv i j
  rw [source_err,mul_zero,zero_add,show (source g).amp i=δ by simp [amp,source],
    returns,Matrix.sub_apply,mul_sub] at h
  have e : (((1:PM) i j):S) = (1:M) i j := by simp [Matrix.one_apply,apply_ite]
  rw [core,← clear_graph p.inv,Matrix.smul_apply,smul_eq_mul,Polynomial.coe_sub,
    Polynomial.coe_mul,e,d,Polynomial.coe_sub,Polynomial.coe_one]
  rw [← h,sub_sub_cancel]
  rfl

theorem core_eval (g : Data k) (i j : I) :
    Spec h (core (source g)) i j =
      (1-2*h)*(if i=j then 1 else 0) - (2*h)^N * δ := by
  rw [spec_apply,core_at,ev_poly]
  simp [d,z,series,Matrix.one_apply,apply_ite]

def ones : V := fun _ => 1

theorem AtRoot.vanish (e : AtRoot k h) (g : Data k) :
    ones ᵥ* Spec h (core (source g)) = 0 := by
  funext j
  simp only [vecMul,dotProduct,core_eval,ones,one_mul,Pi.zero_apply,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [e.eq]
  ring

theorem relation (g : Data k) (s : Side k) :
    core s = castSeries s.U * core (source g) := by
  obtain ⟨w,p⟩ := pole
  rw [core,core,← clear_graph p.inv,← clear_graph p.inv,Matrix.mul_smul,
    (s.compare g).intertwines p.inv,mul_one]

theorem pass (e : AtRoot k h) (g : Data k) (s : Side k) :
    Spec h (core s) = Spec h (castSeries s.U) * Spec h (core (source g)) := by
  rw [relation g s]
  apply spec_mul e.pos.le (e.le.trans hrR).le
  · exact fun i j => poly_inside Rp.le (s.integer i j)
  obtain ⟨w,p⟩ := pole
  rw [core,← clear_graph p.inv,show 1-(z:S) = divisor r by
    rw [← one_minus,d,Polynomial.coe_sub,Polynomial.coe_one]]
  exact clear_graph_inside p ((source g).valid g)

end WilliamsSSE.Paper.Forbidden
end
