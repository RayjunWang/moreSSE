import Paper.TimeTransient

/-! # Recomputing both the smaller graph and its prescribed action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Recognize (labels)
namespace Reduction
variable {I J K : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] [∀ x, Fintype (K x)] [∀ x, LinearOrder (K x)]
  {i j : ∀ x, I x} {o : ∀ x, J x} {P : ∀ x, I x → Prop}
variable {m k l : X → ℕ} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {B : ∀ x, Matrix (J x) (J x) ℕ} {U T : ∀ x, Matrix (I x) (J x) ℤ}
  {F : ∀ x, Matrix (I x) (I x) ℤ} {V : ∀ x, Matrix (J x) (K x) ℤ}

theorem Input.reduceSource (q : Input Γ A B U) (s : Vertex Γ i) :
    Input Γ (fun x => lastFactor (A x) (i x) * firstFactor (A x) (i x)) B
      (fun x => ints (lastFactor (A x) (i x)) * U x) := by
  have r := q.left.first q.rows s
  have t := q.left.last q.rows s
  exact ⟨q.rows.subtype s.other,q.cols,(t.mul r q.rows).congr fun _ => (ints_mul ..).symm,
    q.right,t.mul q.mat q.rows⟩

theorem Input.reduceTarget (q : Input Γ A B U) (s : Vertex Γ o) :
    Input Γ A (fun x => lastFactor (B x) (o x) * firstFactor (B x) (o x))
      (fun x => U x * ints (firstFactor (B x) (o x))) := by
  have r := q.right.first q.cols s
  have t := q.right.last q.cols s
  exact ⟨q.rows,q.cols.subtype s.other,q.left,(t.mul r q.cols).congr fun _ => (ints_mul ..).symm,
    q.mat.mul r q.cols⟩

theorem Input.fin {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
    {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ} {U : ∀ x, Pivot.Z (m x) (n x)}
    (p : Entries Γ fun x => ints (A x)) (t : Entries Γ fun x => ints (B x))
    (q : Entries Γ U) (a : Brief Γ m) (b : Brief Γ n) : Input Γ A B U :=
  ⟨.fin a,.fin b,.ofFin p,.ofFin t,.ofFin q⟩

end Reduction

end WilliamsSSE.Paper.Fast
end
