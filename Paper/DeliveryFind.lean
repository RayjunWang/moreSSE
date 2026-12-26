import Paper.DeliveryObservation

/-! # Selecting a readable representative with a prescribed continuation -/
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
open MulOpposite
open Corner (Object Loop Pair Cleared)
open Comparison (evaluate)
variable {O : ∀ x, Object (Λ x) (z x) (e x)} {T : ∀ x, Set (Loop (O x))}
  {k B : X → ℕ} {u : ∀ x, List (Loop (O x) × ℕ)}
  {g : ∀ x, Pair (Λ x) (z x) (e x) (f x)}

def Ready (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s : X → ℕ} {Λ : ∀ x, Subring (E x)} {z e f : ∀ x, E x}
    (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) (w : ∀ x, Pair (Λ x) (z x) (e x) (f x)) :=
  ∃ j, Small Γ.size j ∧
    (∀ x, Cleared (Λ x) (z x) (j x) (w x).forward (w x).back) ∧
    Coordinates Γ o (fun x => z x^j x*(w x).forward)

theorem Stock.choose (d : OrderData Γ Λ o) (p : Stock Γ O f o)
    (q : Coordinates Γ o e) (b : Short Γ B)
    {S : ∀ x, Pair (Λ x) (z x) (e x) (f x) → Prop}
    (h : ∀ x (T : Set (Loop (O x))), Corner.All T →
      ∀ y : Pair (Λ x) (z x) (e x) (f x), ∃ l : List (Loop (O x) × ℕ),
        l.length ≤ B x ∧ (∀ a ∈ l, a.1 ∈ T ∧ a.2<2^B x) ∧ S x (y.adjust (evaluate l))) :
    ∃ w, Ready Γ o w ∧ ∀ x, S x (w x) := by
  obtain ⟨T,_,u,w,t,r⟩ := p
  choose l a i g using fun x => h x (T x) (u.generates x) (w x)
  exact ⟨_,u.adjust d q b a i t r,g⟩

end WilliamsSSE.Paper.Machine
end
