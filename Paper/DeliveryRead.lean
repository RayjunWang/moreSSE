import Paper.DeliveryBasis

/-! # After clearing, the integral observation has readable entries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : X → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
  {d : X → ℕ} {ι : ∀ x, E x →ₗ[ℚ] Matrix (J x) (J x) ℚ}
  {W : ∀ x, Fin (s x) → Matrix (J x) (J x) ℤ}
  {C : ∀ x, Matrix (J x) (J x) ℤ}
open StableOrder
variable {T U : ∀ x, Matrix (J x) (J x) ℤ}
  {ρ : ∀ x, E x →ₐ[ℚ] Matrix (J x) (J x) ℚ} {P : ∀ x, E x}
  {q i k : X → ℕ}

theorem Model.read {R : ∀ x, Subring (Matrix (J x) (J x) ℤ)}
    {B : ∀ x, Matrix (J x) (J x) ℕ} {D A : ∀ x, R x}
    (g : Model Γ o (fun x => (ρ x).toLinearMap) d W)
    (p : OrderData Γ Λ o) (c : Stored Γ C)
    (v : ∀ x, up (C x)=(d x:ℚ) • ρ x (P x)) (t : Stored Γ (fun x => (D x).val))
    (u : Small Γ.size i)
    (w₀ : ∀ x, Corner.Clock (Λ x) (z x) (B x) (watch (ρ x) (P x)) (D x) (q x) (i x))
    (h : Coordinates Γ o (fun x => z x^k x*w x))
    (l : ∀ x, Corner.Reads (watch (ρ x) (P x)) (D x) (i x+k x) (w x) (A x)) :
    Stored Γ (fun x => (A x).val) := by
  refine g.output p c v h (t.pow u g.size) ?_
  intro x
  rw [map_pow,(w₀ x).power,← Matrix.mul_assoc,← pow_add]
  exact l x

end WilliamsSSE.Paper.Machine
end
