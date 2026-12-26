import Paper.StationaryPresentation

/-!
# Commutation with one time step is polynomial linearity
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Bridge
variable {m n k a : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n}

def transfer (f : D B →ₗ[ℤ] D A) : Presentation B →ₗ[ℤ] Presentation A :=
  ((presentationEquiv A).toLinearMap.comp f).comp (presentationEquiv B).symm.toLinearMap

theorem transfer_eval (f : D B →ₗ[ℤ] D A) (x : D B) :
    transfer f (presentationEquiv B x) = presentationEquiv A (f x) := by
  change presentationEquiv A (f ((presentationEquiv B).symm _)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem transfer_smul (f : D B →ₗ[ℤ] D A)
    (h : ∀ x, f (time B x) = time A (f x)) (q : ℤ[X]) (z : Presentation B) :
    transfer f (q • z) = q • transfer f z := by
  have g (y : Presentation B) : transfer f ((X:ℤ[X]) • y) = (X:ℤ[X]) • transfer f y := by
    obtain ⟨x,rfl⟩ := (presentationEquiv B).surjective y
    rw [← presentation_time,transfer_eval,h,presentation_time,transfer_eval]
  have u (i : ℕ) : transfer f ((X:ℤ[X])^i • z) = (X:ℤ[X])^i • transfer f z := by
    induction i with
    | zero => rw [pow_zero,one_smul,one_smul]
    | succ k ih => rw [pow_succ',mul_smul,g,ih,mul_smul]
  induction q using Polynomial.induction_on' with
  | add p q a b => rw [add_smul,map_add,a,b,add_smul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,mul_smul,mul_smul,show C c = (c : ℤ[X]) by simp,
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul,u]

theorem polynomial_iff (f : D B →ₗ[ℤ] D A) :
    (∀ x, f (time B x) = time A (f x)) ↔
    ∃ F : Presentation B →ₗ[ℤ[X]] Presentation A,
      ∀ x, F (presentationEquiv B x) = presentationEquiv A (f x) := by
  constructor
  · intro h
    exact ⟨{ toFun := transfer f
             map_add' := map_add _
             map_smul' := transfer_smul f h },transfer_eval f⟩
  rintro ⟨F,r⟩ x
  apply (presentationEquiv A).injective
  rw [← r,presentation_time,map_smul,r,presentation_time]

end WilliamsSSE.Paper.Stationary
end
