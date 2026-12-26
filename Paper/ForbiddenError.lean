import Paper.ForbiddenWhole

/-! # The weighted row estimate for the regular remainder -/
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

namespace Side
variable (s : Side k)

def costAt (i j : I) : ℝ := s.c i j * (3*r^N) + δ * (3 * (18*b*r^N))

theorem fits (g : Data k) (i j : I) : Fits (s.E i j) (s.costAt i j) :=
  (s.charge i j).neg.add ((Fits.const dp.le).mul
    (((Fits.zpower _).relax g.wide.le).mul (s.cost i)))

theorem row_cost (i : I) :
    ∑ j, s.costAt i j ≤ (9 + 162*b*δ)*r^N := by
  simp only [costAt,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have l := mul_le_mul_of_nonneg_right (s.budget i)
    (by have := rp; positivity : 0 ≤ 3*r^N)
  linarith

theorem row_norm (g : Data k) (i : I) :
    ∑ j, weight R (s.T i j) ≤ (9 + 162*b*δ)*r^N := by
  apply le_trans _ (s.row_cost i)
  exact Finset.sum_le_sum fun j _ => (s.fits g i j).neg _

theorem uniform (g : Data k) (i j : I) : Fits (s.E i j) (δ/4) := by
  have nn (l : I) : 0 ≤ s.costAt i l := Size.nonneg Rp.le (s.fits g i l)
  have h : s.costAt i j ≤ ∑ l, s.costAt i l :=
    Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ j)
  exact (s.fits g i j).relax ((h.trans (s.row_cost i)).trans (er_slack g.large).le)

theorem coeff_low (g : Data k) (i j : I) (m : ℕ) :
    -(δ/4) ≤ (s.E i j).coeff m*r^m := by
  have t := (s.uniform g i j).entry m
  rw [← abs_of_nonneg (pow_nonneg rp.le m),← abs_mul] at t
  exact (abs_le.mp t).1

end Side

end WilliamsSSE.Paper.Forbidden
end
