import Paper.CheckAdmission

/-! # From a prescribed-map decision to verification of a filtered pair -/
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

def Prescribed : Prop :=
  ∀ {X : Type} {Γ : View X} {m n η : X → ℕ}
    {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
    {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
    {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ},
    Can Γ Γ.size → Data Γ A η → Data Γ B η → Entries Γ U →
    (∀ x, Components.Recurrent (A x)) → (∀ x, Components.Recurrent (B x)) →
    (∀ x, Prescription.Admissible (A x) (B x) (U x)) →
    Test Γ fun x => Linear.Lifts (A x) (B x) (U x)

theorem periodPositive (h : ℕ) : 0 < Linear.period h :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)

theorem checked (v : Prescribed) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η) (t : Visible Γ r s) (u : Visible Γ s r)
    (p : Entries Γ U) (w : Entries Γ V)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (c : Can Γ l) (d : Short Γ l) (e : ∀ x, m x ≤ l x) (f : ∀ x, n x ≤ l x)
    (h : ∀ x, Linear.Frame (A x) (r x) (Linear.period (l x)))
    (j : ∀ x, Linear.Frame (B x) (s x) (Linear.period (l x)))
    (z : ∀ x, Linear.Pair (A x) (B x) (r x) (s x) (Linear.period (l x)) (U x) (V x) (k x)) :
    Test Γ (fun x => Linear.Lifts (A x) (B x) (U x)) := by
  let P (x : X) := Prescription.Admissible (A x) (B x) (U x)
  have g : Test Γ P := (signs_test a b t u p w ra rb c d e f h j z).congr
    fun x => admits (periodPositive _) (h x) (j x) (z x)
  let i := Query.incl Γ P
  have q := v (Γ:=Γ.sub P) (y.pull i) (a.pull i) (b.pull i) (p.pull i)
    (fun x => ra x) (fun x => rb x) (fun x => x.property)
  exact (g.guard (Q:=fun x => Linear.Lifts (A x) (B x) (U x)) q).congr fun x =>
    ⟨And.right,fun r => ⟨from_lift r (z x).lag.forward,r⟩⟩

end WilliamsSSE.Paper.Machine
end
