import Paper.RegisterFamily

/-! # Reading the selected lifts and small samples -/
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

theorem GraphWidth.after {s : X → ℕ} (p : GraphWidth Γ s n N d) (v : Y → X) :
    GraphWidth (Γ.after v) (fun y => s (v y)) (fun y => n (v y))
      (fun y => N (v y)) (fun y => d (v y)) :=
  ⟨p.dim.after v,p.rank.after v,p.radius.after v,p.scale.after v,fun _ => p.pos _⟩

theorem Passage.selected (u : Passage Γ Λ Ω π z h o b L)
    (p : BasisData Γ Ω b (fun x => π x (e x)) c N)
    (v : GraphWidth Γ t n M d) (ye : Coordinates Γ o e)
    (t₀ : Small Γ.size j) (w : ∀ x, k x≤j x) (g : ∀ x, Loop (O x))
    (ab : ∀ x, Built (π x) (b x) (L x) (k x) (g x).val ∧
      ((u.reduction x).down (g x).val).matrix (c x) (c x) ∈
        labelsAt (Local.coeff (b x) (π x (z x))) (d x)
          (Address.addr (M x) (Corner.model (b x) (c x)))) :
    Coordinates Γ o (fun x => z x^j x * (g x).val.forward) :=
  u.read p p ye ye t₀ w (g:=fun x => (g x).val) (fun x => (ab x).1)
    (v.loop (fun x => (ab x).2))

theorem Passage.sample (u : Passage Γ Λ Ω π z h o b L)
    (ye : Coordinates Γ o e) (t₀ : Small Γ.size j) (g : ∀ x, Loop (O x))
    (b₀ : Small Γ.size B) (l : ∀ x, g x ∈ Corner.samples (O x) (o x) (I x) (B x)) :
    Coordinates Γ o (fun x => z x^j x * (g x).val.forward) := by
  have a : Coordinates Γ o (fun x => Corner.dev (g x)) :=
    u.start.limited b₀ (fun x => (l x).2.1) (fun x => (l x).2.2)
  exact u.early t₀ ((a.add ye).congr fun _ => sub_add_cancel ..)

end WilliamsSSE.Paper.Machine
end
