import Paper.DeliveryReduced

/-! # Uniform lifting without an input quotient -/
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
open Corner (Pair Object Reduction Cleared)
open WilliamsSSE.Order (part)
variable {j k N M h H : X → ℕ}
  {L : ∀ x, Fin (t x) → E x}
  {c : ∀ x, Basis (Fin (n x)) ℚ (part (π x (e x)))}
  {l : ∀ x, Basis (Fin (n x)) ℚ (part (π x (f x)))}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}
open Corner (Loop)
variable {O : ∀ x, Object (Λ x) (z x) (e x)}
  {I : ∀ x, Ideal (E x)} {d B C r' m : X → ℕ}
open Corner (cap room limited)
variable {α β γ α' β' γ' : X → ℕ}
open StableOrder
open WilliamsSSE.Order (regular)
variable {ρ : ∀ x, E x →ₐ[ℚ] F x} {q : X → ℕ}

theorem reduced_stock
    (p : OrderData Γ Λ o) (c : Coordinates Γ o z)
    (m : ∀ x, Forms.ProductBound (o x) (2^α x))
    (r : Short Γ α) (h : Short Γ β)
    (le : ∀ x, limited (o x) (2^β x) (e x)) (lf : ∀ x, limited (o x) (2^β x) (f x))
    (O : ∀ x, Object (Λ x) (z x) (e x)) (W : ∀ x, Object (Λ x) (z x) (f x))
    (a : ∀ x, ∃ y, y*z x=1) (j : ∀ x, z x ∈ Λ x) (d₀ : ∀ x, 0<d x) (ds : Small Γ.size d)
    (scalar : ∀ x, ∃ u ∈ Λ x, z x*u=d x^q x • (1:E x))
    (y : ∀ x, Pair (Λ x) (z x) (e x) (f x)) :
    Stock Γ O f o := by
  let _ : ∀ x, FiniteDimensional ℚ (E x) := fun x => Module.Finite.of_basis (o x)
  have u (x) : WilliamsSSE.Order.Reduction (reduced (E x)) 1 (regular (E x)) :=
    WilliamsSSE.Order.quotient WilliamsSSE.Order.isTrace (fun _ => Commute.one_left _)
  exact take_stock (I:=fun x => discard (E x)) u (fun x b => ((u x).zero b).symm)
    p c m r h le lf O W a j d₀ ds scalar y

end WilliamsSSE.Paper.Machine
end
