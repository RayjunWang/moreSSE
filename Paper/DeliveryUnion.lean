import Paper.DeliverySelect

/-! # Uniformity on the union of the two generator families -/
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

theorem Passage.supply (u : Passage Γ Λ Ω π z h o b L)
    (p : BasisData Γ Ω b (fun x => π x (e x)) c N)
    (v : GraphWidth Γ t n M d) (ye : Coordinates Γ o e)
    (t₀ : Small Γ.size j) (w : ∀ x, k x≤j x) (b₀ : Small Γ.size B)
    (T : ∀ x, Set (Loop (O x))) (i : ∀ x, Corner.All (T x))
    (q : ∀ x, ∀ g ∈ T x, Cleared (Λ x) (z x) (j x) g.val.forward g.val.back)
    (ab : ∀ x, ∀ g ∈ T x, g ∈ Corner.samples (O x) (o x) (I x) (B x) ∨
      Built (π x) (b x) (L x) (k x) g.val ∧
      ((u.reduction x).down g.val).matrix (c x) (c x) ∈
        labelsAt (Local.coeff (b x) (π x (z x))) (d x)
          (Address.addr (M x) (Corner.model (b x) (c x)))) :
    Supply Γ o j T := by
  refine ⟨i,t₀,q,?_⟩
  intro Y f g t
  let P (y : Y) := g y ∈ Corner.samples (O (f y)) (o (f y)) (I (f y)) (B (f y))
  apply Coordinates.split P
  · let r : {y // P y} → X := fun y => f y.val
    exact (u.after r).sample (I:=fun y => I (r y)) (ye.after r) (t₀.after r)
      (fun y => g y.val) (b₀.after r) (fun y => y.property)
  let r : {y // ¬P y} → X := fun y => f y.val
  exact (u.after r).selected (p.after r) (v.after r) (ye.after r) (t₀.after r)
    (k:=fun y => k (r y)) (fun y => w (r y)) (fun y => g y.val)
    (fun y => (ab (r y) _ (t y.val)).resolve_left y.property)

end WilliamsSSE.Paper.Machine
end
