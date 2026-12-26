import Paper.RegisterPiecewise

/-! # Readable data for lifting through a nilpotent quotient -/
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

def Built {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
    {t : ℕ} {Λ : Subring E} {z e f : E} (π : E →+* F)
    (b : Basis (Fin t) ℚ F) (L : Fin t → E) (k : ℕ) (g : Pair Λ z e f) :=
  z^k*g.forward=e*sectionAt b L ((π z)^k*π g.forward)*f

structure Passage (Γ : View X) {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
    {s t : X → ℕ} (Λ : ∀ x, Subring (E x)) (Ω : ∀ x, Subring (F x))
    (π : ∀ x, E x →+* F x) (z : ∀ x, E x) (h : X → ℕ)
    (o : ∀ x, Basis (Fin (s x)) ℚ (E x)) (b : ∀ x, Basis (Fin (t x)) ℚ (F x))
    (L : ∀ x, Fin (t x) → E x) : Prop where
  start : OrderData Γ Λ o
  finish : OrderData Γ Ω b
  reduction : ∀ x, Reduction (Λ x) (Ω x) (π x) (z x) (h x)
  central : ∀ x y, Commute (π x (z x)) y
  clock : Coordinates Γ o z
  image : Coordinates Γ b (fun x => π x (z x))
  lifts : ∀ x i, L x i ∈ Λ x
  equations : ∀ x i, π x (L x i)=b x i
  bounded : ∃ a, Small Γ.size a ∧ ∀ x i, Corner.limited (o x) (a x) (L x i)

namespace Passage

theorem after (u : Passage Γ Λ Ω π z h o b L) (v : Y → X) :
    Passage (Γ.after v) (fun y => Λ (v y)) (fun y => Ω (v y)) (fun y => π (v y))
      (fun y => z (v y)) (fun y => h (v y)) (fun y => o (v y)) (fun y => b (v y))
      (fun y => L (v y)) := by
  obtain ⟨a,t,q⟩ := u.bounded
  exact ⟨u.start.after v,u.finish.after v,fun _ => u.reduction _,fun _ => u.central _,
    u.clock.after v,u.image.after v,fun _ => u.lifts _,fun _ => u.equations _,_,t.after v,fun _ => q _⟩

theorem later (u : Passage Γ Λ Ω π z h o b L) (p : Small Γ.size j)
    (e : ∀ x, k x ≤ j x) (q : Coordinates Γ o (fun x => z x^k x*w x)) :
    Coordinates Γ o (fun x => z x^j x*w x) := by
  have v : Small Γ.size (fun x => j x-k x) := p.mono fun _ => Nat.sub_le _ _
  exact (u.start.delay u.clock (fun x => (u.reduction x).mem)
    (fun x => (u.reduction x).central) q v).congr fun x => by
      rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (e x)]

end Passage

end WilliamsSSE.Paper.Machine
end
