import Paper.DeliveryTwo

/-! # Preserving the word lift under compression -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay Williams.Components WilliamsSSE.Filtered
variable {J K R : X → Type}
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)]
  [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)]
  [∀ x, PartialOrder (R x)] [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]
  {A : ∀ x, Matrix (J x) (J x) ℕ} {D : ∀ x, Matrix (K x) (K x) ℕ}
  {l : ∀ x, J x → R x} {r : ∀ x, K x → R x}
  {q k : X → ℕ}
  {U : ∀ x, Matrix (J x) (K x) ℤ} {V : ∀ x, Matrix (K x) (J x) ℤ}
open Module
open Corner (Observation Clock Mark WordLift Object Pair port combined Reads Cleared)
open StableOrder (watch)
variable {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  {Λ : ∀ x, Subring (E x)}
  {s d c η θ α β : X → ℕ}
  {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {z e f P : ∀ x, E x}
  {ρ : ∀ x, E x →ₐ[ℚ] Matrix (J x ⊕ K x) (J x ⊕ K x) ℚ}
  {ψ : ∀ x, E x →ₗ[ℚ] Matrix (J x ⊕ K x) (J x ⊕ K x) ℚ}
  {a : ∀ x, Linear.Frame (A x) (l x) (q x)}
  {b : ∀ x, Linear.Frame (D x) (r x) (q x)}
  {O : ∀ x, Object (Λ x) (z x) (e x)}
  {W : ∀ x, Fin (s x) → Matrix (J x ⊕ K x) (J x ⊕ K x) ℤ}
  {C : ∀ x, Matrix (J x ⊕ K x) (J x ⊕ K x) ℤ}
  {y : ∀ x, Pair (Λ x) (z x) (e x) (f x)}

theorem Stock.prepare (d₀ : OrderData Γ Λ o) (p : Stock Γ O f o)
    (i : Few Γ J) (u : Coordinates Γ o e) (ra : ∀ x, Components.Recurrent (A x))
    (t : ∀ x, 0<q x)
    (obs : ∀ x, Observation (Λ x) (o x) (combined (A x) (D x)) (ψ x) (η x) (θ x))
    (w : ∀ x, Clock (Λ x) (z x) (combined (A x) (D x)) (ψ x) (port (a x) (b x)) (q x) (c x))
    (f₁ : ∀ x, Mark (ψ x) (port (a x) (b x)) (c x) (e x) (Filtered.fst (A x) (D x) (l x) (r x)))
    (z₀ : ∀ x, z x ∈ Λ x)
    (good : ∀ x, WordLift (a x) (b x) (ψ x) (y x).forward) :
    ∃ v : ∀ x, Pair (Λ x) (z x) (e x) (f x), Ready Γ o v ∧
      ∀ x, WordLift (a x) (b x) (ψ x) (v x).forward := by
  apply Stock.choose (S:=fun x y => WordLift (a x) (b x) (ψ x) y.forward)
    d₀ p u (Comparisons.stateBits_short i)
  intro x T h seed
  exact Comparison.compress (ra x) (t x) (obs x) (w x) (f₁ x) (z₀ x)
    T h seed (y x) (good x)

end WilliamsSSE.Paper.Machine
end
