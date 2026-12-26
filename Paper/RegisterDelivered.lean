import Paper.RegisterPassage

/-! # Coordinates of the prescribed forward representative -/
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

theorem BasisData.after {c' : ∀ x, Basis (Fin (n x)) ℚ (part (e x))} (p : BasisData Γ Λ o e c' N) (v : Y → X) :
    BasisData (Γ.after v) (fun y => Λ (v y)) (fun y => o (v y)) (fun y => e (v y))
      (fun y => c' (v y)) (fun y => N (v y)) :=
  ⟨p.size.after v,p.room.after v,p.cap.after v,fun _ => p.basis _⟩

theorem Passage.read (u : Passage Γ Λ Ω π z h o b L)
    (p : BasisData Γ Ω b (fun x => π x (e x)) c N)
    (q : BasisData Γ Ω b (fun x => π x (f x)) l M)
    (ye : Coordinates Γ o e) (yf : Coordinates Γ o f)
    (t : Small Γ.size j) (v : ∀ x, k x≤j x)
    (a : ∀ x, Built (π x) (b x) (L x) (k x) (g x))
    (r : Recorded Γ (fun x => ((u.reduction x).down (g x)).matrix (c x) (l x))) :
    Coordinates Γ o (fun x => z x^j x * (g x).forward) := by
  have y := p.delayed u.finish q u.image (fun x => (u.reduction x).maps _ (u.reduction x).mem)
    u.central (t.mono v) (fun x => (u.reduction x).down (g x)) r
  obtain ⟨d,s,m⟩ := u.bounded
  have w := u.start.sectionAt u.finish y s u.lifts m
  exact u.later t v ((u.start.mul (u.start.mul ye w) yf).congr fun x => (a x).symm)

theorem Passage.early (u : Passage Γ Λ Ω π z h o b L) (p : Small Γ.size j)
    (q : Coordinates Γ o w) : Coordinates Γ o (fun x => z x^j x*w x) :=
  u.start.delay u.clock (fun x => (u.reduction x).mem)
    (fun x => (u.reduction x).central) q p

end WilliamsSSE.Paper.Machine
end
