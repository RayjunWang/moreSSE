import Paper.DeliveryLagBits

/-! # Bounds for a graph selected from a family of corners -/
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

theorem Small.bits (Γ : View X) (h : Small Γ.size d) :
    ∃ v, Short Γ v ∧ ∀ x, Forms.Fits (d x) (v x) := by
  obtain ⟨p,t⟩ := h
  exact ⟨_,Short.iff.mpr ⟨p,fun _ => le_rfl⟩,t⟩

theorem Small.cap (p : Short Γ n) (q : Small Γ.size N) :
    Small Γ.size (fun x => Forms.cap (n x) (N x)) := by
  obtain ⟨_,a,b⟩ := q.bits Γ
  exact (Forms.capBits_short p a).bound.mono fun x => Forms.cap_bits _ (b x)

theorem Small.room (p : Short Γ t) (q : Short Γ n)
    (i : Small Γ.size r) (j : Small Γ.size B) :
    Small Γ.size (fun x => Corner.room (t x) (n x) (r x) (B x)) := by
  obtain ⟨_,a,b⟩ := i.bits Γ
  obtain ⟨_,g,l⟩ := j.bits Γ
  exact (Corner.roomBits_short p q a g).bound.mono fun x => Corner.room_size _ _ (b x) (l x)

theorem Small.samples (p : Short Γ s) (q : Short Γ h)
    (i : Small Γ.size r) (j : Small Γ.size B) (k : Small Γ.size H) :
    Small Γ.size (fun x => Corner.cap (s x) (r x) (B x) (H x) (h x)) := by
  obtain ⟨_,a,b⟩ := i.bits Γ
  obtain ⟨_,g,l⟩ := j.bits Γ
  obtain ⟨_,u,v⟩ := k.bits Γ
  exact (Corner.capBits_short p q a g u).bound.mono fun x => Corner.cap_bits _ _ (b x) (l x) (v x)

theorem Small.graph (p : Short Γ s) (q : Short Γ n) (i : Small Γ.size r)
    (j : Small Γ.size B) (k : Small Γ.size d) (eq : ∀ x, M x=
      Local.total (n x) (Forms.limit (s x) (n x) (r x)) (d x)
        (Forms.cap (n x) (Corner.room (s x) (n x) (r x) (B x)))) :
    ∃ a, Short Γ a ∧ (∀ x, Forms.Fits (M x) (a x)) ∧ ∀ x, Forms.Fits (d x) (a x) := by
  obtain ⟨_,a,b⟩ := i.bits Γ
  obtain ⟨_,g,l⟩ := j.bits Γ
  obtain ⟨_,u,v⟩ := k.bits Γ
  refine ⟨_,Corner.allowance_short p q a g u,fun x => ?_,fun x =>
    (Corner.allowances (s x) (n x) (b x) (l x) (v x)).2⟩
  rw [eq]
  exact (Corner.allowances _ _ (b x) (l x) (v x)).1

end WilliamsSSE.Paper.Machine
end
