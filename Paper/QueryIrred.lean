import Paper.QueryOrdered

/-! # The primitive subroutine suffices on communicating inputs -/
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
open Finset
open Williams.Components hiding Allowed Recurrent Phases
variable {i j : ∀ x, Fin (m x)}
  {g : ∀ x, Fin (m x) → ℕ} {h : ∀ x, Fin (n x) → ℕ}
open Prescription (Admissible early transfer)

def PrimitiveTest : Prop :=
  ∀ {X : Type} {Γ : View X} {m n η : X → ℕ}
    {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
    {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
    {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ},
    Can Γ Γ.size → Data Γ A η → Data Γ B η → Entries Γ U →
    (∀ x, PrimitiveGraph (A x)) → (∀ x, PrimitiveGraph (B x)) →
    (∀ x, Admissible (A x) (B x) (U x)) →
    Test Γ fun x => Linear.Lifts (A x) (B x) (U x)

theorem irreducible_test (v : PrimitiveTest) (y : Can Γ Γ.size)
    (a : Data Γ A η) (b : Data Γ B η) (u : Entries Γ U)
    (ra : ∀ x, Components.Recurrent (A x)) (rb : ∀ x, Components.Recurrent (B x))
    (ia : ∀ x, Communicates (A x)) (z : Index Γ i)
    (w : ∀ x, Admissible (A x) (B x) (U x)) :
    Test Γ fun x => Linear.Lifts (A x) (B x) (U x) := by
  let l := fun x => m x+n x
  have d : Can Γ l := a.order.add b.order
  have t : Short Γ l := a.dim.add b.dim
  let p := fun x => PositiveDelay.period (A x) (i x)
  have k : Can Γ p := a.period z
  have h (x : X) : p x ≤ l x :=
    (Prescription.period_cap _ _).trans ((Fintype.card_fin _).trans_le (Nat.le_add_right _ _))
  have c := a.power k d t (fun _ => Nat.le_add_right _ _) h
  have r := b.power k d t (fun _ => Nat.le_add_left _ _) h
  have g := a.labels z k
  have s := g.transfer c u
  let e := fun x => numbering (label (A x) (i x) (p x)) 0
  let f := fun x => numbering (transfer (A x^p x) (label (A x) (i x) (p x)) (U x)) 0
  have j (x : X) := primitive_query (w x) (ra x) (rb x) (ia x) (i x)
  have j' (x : X) := (j x).2.2.1.rename (e x) (f x)
  have m := v y (c.block g (.lit 0)) (r.block s (.lit 0))
    ((c.early u).part c.order r.order (.lit 0) g s)
    (fun x => Corners.prim_change (j x).1 (e x))
    (fun x => Corners.prim_change (j x).2.1 (f x)) (fun x => (j' x).1)
  exact m.congr fun x => (j' x).2.trans (j x).2.2.2

end WilliamsSSE.Paper.Machine
end
