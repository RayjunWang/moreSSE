import Paper.PerronCompare

/-!
# The resolvent criterion and its exact determinant implementation
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix _root_.WilliamsSSE.Paper.Oscillation
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ}
  {w x : I → ℝ} {i : I} {r : ℝ} {h t : ℕ}

theorem inverse_solves (u : IsUnit (pencil A t h)) (z : I → ℝ) :
    pencil A t h *ᵥ ((pencil A t h)⁻¹ *ᵥ z) = z := by
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp u),one_mulVec]

theorem inverse_positive (p : Normal A r w x i) (e : h*r<t)
    {z : I → ℝ} (a : 0 ≤ z) : 0 ≤ (pencil A t h)⁻¹ *ᵥ z :=
  reflect_order p e (by rw [inverse_solves (invertible p e)]; exact a)

theorem inverse_iff (p : Normal A r w x i) (t h : ℕ) :
    h*r<t ↔ IsUnit (pencil A t h) ∧ 0 ≤ (pencil A t h)⁻¹ *ᵥ (fun _ => 1) := by
  constructor
  · intro e
    exact ⟨invertible p e,inverse_positive p e (fun _ => zero_le_one)⟩
  · rintro ⟨u,c⟩
    exact compare_of_solution p (inverse_solves u _) c

theorem test_inverse (p : Normal A r w x i) (t h : ℕ) :
    above A t h = true ↔ IsUnit (pencil A t h) ∧ 0 ≤ (pencil A t h)⁻¹ *ᵥ (fun _ => 1) :=
  (above_iff p t h).trans (inverse_iff p t h)

end WilliamsSSE.Paper.PerronTest
end
