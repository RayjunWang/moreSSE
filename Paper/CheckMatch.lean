import Paper.CheckChoice

/-! # Eliminating the alignment guess -/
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

def Accept {m n : ℕ} {R : Type} [PartialOrder R] (A : Matrix (Fin m) (Fin m) ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) (r : Fin m → R) (q : ℕ)
    (U : Matrix (Fin m) (Fin n) ℤ) (V : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) : Prop :=
  ∃ s, (Linear.Frame B s q ∧ Linear.Pair A B r s q U V k) ∧ Linear.Lifts A B U

theorem matched_test (v : Prescribed) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η)
    (p : Entries Γ U) (w : Entries Γ V) (g : Can Γ k)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (c : Can Γ l) (d : Short Γ l) (e : ∀ x, m x ≤ l x) (f : ∀ x, n x ≤ l x)
    (h : ∀ x, Linear.Frame (A x) (r x) (Linear.period (l x))) :
    Test Γ fun x => Accept (A x) (B x) (r x) (Linear.period (l x)) (U x) (V x) (k x) := by
  have j : Test Γ fun x => ∃ z : Fin (n x) → Fin (m x),
      (Linear.Frame (B x) (r x ∘ z) (Linear.period (l x)) ∧
      Linear.Pair (A x) (B x) (r x) (r x ∘ z) (Linear.period (l x)) (U x) (V x) (k x)) ∧
      Linear.Lifts (A x) (B x) (U x) := by
    refine b.order.existsMaps b.dim a.order ?_
    intro Y Δ i z o
    exact witness_test v ((y.pull i).congr i.same) (a.pull i) (b.pull i)
      (p.pull i) (w.pull i) (g.pull i) (fun _ => ra _) (fun _ => rb _)
      (c.pull i) (d.pull i) (fun _ => e _) (fun _ => f _) (fun _ => h _) o
  refine j.congr fun x => ⟨fun ⟨_,u⟩ => ⟨_,u⟩,?_⟩
  rintro ⟨s,t⟩
  choose z ez using fun i => (h x).onto (s i)
  exact ⟨z,by rw [show r x ∘ z = s from funext ez]; exact t⟩

end WilliamsSSE.Paper.Machine
end
