import Paper.TimeMatrixLoop
import Paper.FactorBits

/-! # Signed coefficient access through a prescribed degree -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial Finset
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}

def Through (Γ : View U) (d : U → ℕ) (F : U → Z) : Prop :=
  ∀ ⦃V : Type⦄ ⦃Δ : View V⦄ (v : Query Δ Γ) {j : V → ℕ}, Can Δ j →
    (∀ y, j y ≤ d (v y)) → Signed Δ fun y => (F (v y)).coeff (j y)

namespace Through

theorem pull (p : Through Γ d F) (v : Query Δ Γ) :
    Through Δ (fun y => d (v y)) (fun y => F (v y)) := by
  intro _ _ w j h e
  exact p (v.comp w) h e

theorem coeff (p : Through Γ d F) (q : Can Γ i) (h : ∀ x, i x ≤ d x) :
    Signed Γ fun x => (F x).coeff (i x) := p (.id Γ) q h

theorem congr (p : Through Γ d F) (h : ∀ x, F x = G x) : Through Γ d G := by
  rw [← funext h]
  exact p

theorem zero : Through Γ d (fun _ => 0) := by
  intro _ _ _ j _ _
  exact (Signed.lit 0).congr fun _ => (coeff_zero _).symm

theorem one : Through Γ d (fun _ => 1) := by
  intro _ _ _ j h _
  exact (Signed.choose (h.eq (.lit 0)) (.lit 1) (.lit 0)).congr fun _ => coeff_one.symm

theorem monomial (h : Can Γ i) : Through Γ d (fun x => X^i x) := by
  intro _ _ v j r _
  exact (Signed.choose (r.eq (h.pull v)) (.lit 1) (.lit 0)).congr fun _ => (coeff_X_pow ..).symm

theorem time : Through Γ d (fun _ => X) :=
  (monomial (.lit 1)).congr (fun _ => pow_one _)

theorem neg (p : Through Γ d F) : Through Γ d (fun x => -F x) := by
  intro _ _ v j h e
  exact (p v h e).minus.congr fun _ => (coeff_neg ..).symm

theorem add (p : Through Γ d F) (q : Through Γ d G) :
    Through Γ d (fun x => F x + G x) := by
  intro _ _ v j h e
  exact ((p v h e).add (q v h e)).congr fun _ => (coeff_add ..).symm

theorem sub (p : Through Γ d F) (q : Through Γ d G) :
    Through Γ d (fun x => F x - G x) := by
  intro _ _ v j h e
  exact ((p v h e).sub (q v h e)).congr fun _ => (coeff_sub ..).symm

theorem cut (p : Through Γ d F) (q : Can Γ n) :
    Through Γ d (fun x => Factorial.clip (n x) (F x)) := by
  intro _ _ v j h e
  exact (Signed.choose (h.le (q.pull v)) (p v h e) (.lit 0)).congr
    fun _ => (Factorial.clip_coeff ..).symm

end Through

end WilliamsSSE.Paper.Fast.Materialize
end
