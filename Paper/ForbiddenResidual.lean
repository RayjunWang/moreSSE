import Paper.ForbiddenFactor

/-! # Bounding every nonconstant coefficient of the reduced determinant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h x y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}

theorem AtRoot.reduced_bound (e : AtRoot k h) (g : Data k) :
    weight R (1 - reduced k h) ≤ 9*b*δ := by
  have eq : ∃ m : ℕ, 2*k = m+1 := Nat.exists_eq_succ_of_ne_zero
    (by have t := g.pos; omega)
  obtain ⟨m,hm⟩ := eq
  let f : ℕ → P := fun j => C (1-2*h)*series h⁻¹ ^ (j+1)
  have form : 1-reduced k h = -(∑ j ∈ Finset.range m, f j) := by
    rw [reduced,geom,hm,Finset.sum_range_succ',pow_zero,add_sub_cancel_right,Finset.mul_sum]
    unfold f
    abel
  have l : Fits (∑ j ∈ Finset.range m, f j) ((Finset.range m).card*(9*δ)) :=
    Fits.sum (Finset.range m) f (fun j hj => e.piece g (by
      have t := Finset.mem_range.mp hj
      omega))
  rw [form]
  apply le_trans (l.neg _)
  rw [Finset.card_range]
  have h₀ : (m:ℝ) ≤ b := by rw [← g.exact]; exact_mod_cast (show m ≤ 2*k by omega)
  have q := mul_le_mul_of_nonneg_right h₀ dp.le
  linarith

theorem AtRoot.test (e : AtRoot k h) (g : Data k) :
    RootTest h R (full (source g)).det (reduced k h) 1 := by
  refine ⟨?_,⟨?_⟩⟩
  · rw [determinant,e.factor,Polynomial.coe_mul,div_eq]
  · rw [one_mul]
    exact (e.reduced_bound g).trans root_slack

end WilliamsSSE.Paper.Forbidden
end
