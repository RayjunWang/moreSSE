import Paper.CheckTarget

/-! # A verifier using a freely guessed alignment of the target -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
variable {R : X → Type} [∀ x, PartialOrder (R x)]
  {r : ∀ x, Fin (m x) → R x} {s : ∀ x, Fin (n x) → R x}
variable [∀ x, Fintype (R x)] [∀ x, DecidableEq (R x)]

theorem witness_test (v : Prescribed) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η)
    (p : Entries Γ U) (w : Entries Γ V) (g : Can Γ k)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (c : Can Γ l) (d : Short Γ l) (e : ∀ x, m x ≤ l x) (f : ∀ x, n x ≤ l x)
    (h : ∀ x, Linear.Frame (A x) (r x) (Linear.period (l x)))
    {z : ∀ x, Fin (n x) → Fin (m x)} (o : PositionsOf Γ z) :
    Test Γ fun x =>
      (Linear.Frame (B x) (r x ∘ z x) (Linear.period (l x)) ∧
      Linear.Pair (A x) (B x) (r x) (r x ∘ z x) (Linear.period (l x)) (U x) (V x) (k x)) ∧
      Linear.Lifts (A x) (B x) (U x) := by
  let P (x : X) := Linear.Frame (B x) (r x ∘ z x) (Linear.period (l x)) ∧
    Linear.Pair (A x) (B x) (r x) (r x ∘ z x) (Linear.period (l x)) (U x) (V x) (k x)
  have t := frame_visible a (periodAccess c d) h
  have u : Test Γ P := (target a b (periodAccess c d) h o).and
    (pair_test a b (t.after o) (t.before o) p w (periodAccess c d) g)
  let i := Query.incl Γ P
  apply u.guard
  exact checked v (Γ:=Γ.sub P) (y.pull i) (a.pull i) (b.pull i)
    ((t.after o).pull i) ((t.before o).pull i) (p.pull i) (w.pull i)
    (fun x => ra x) (fun x => rb x) (c.pull i) (d.pull i)
    (fun x => e x) (fun x => f x) (fun x => h x) (fun x => x.property.1)
    (k:=fun x => k x) (fun x => x.property.2)

end WilliamsSSE.Paper.Machine
end
