import Paper.TimeOrderTags

/-! # Simultaneous access to the two diagonal blocks and the specified action -/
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
open Williams.Components (Cell block advance)
open Prescription (early transfer)
variable {g : ∀ x, I x → ℕ} {h : ∀ x, J x → ℕ}

structure Input (Γ : View X) {I J : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
    [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)]
    (A : ∀ x, Matrix (I x) (I x) ℕ) (B : ∀ x, Matrix (J x) (J x) ℕ)
    (U : ∀ x, Matrix (I x) (J x) ℤ) : Prop where
  rows : OrderSize Γ I
  cols : OrderSize Γ J
  left : Access Γ fun x => ints (A x)
  right : Access Γ fun x => ints (B x)
  mat : Access Γ U

namespace Input

theorem pull (p : Input Γ A B U) (v : Query Δ Γ) :
    Input Δ (fun y => A (v y)) (fun y => B (v y)) (fun y => U (v y)) :=
  ⟨p.rows.pull v,p.cols.pull v,p.left.pull v,p.right.pull v,p.mat.pull v⟩

theorem power (p : Input Γ A B U) (a : Brief Γ n) :
    Input Γ (fun x => A x ^ n x) (fun x => B x ^ n x) U :=
  ⟨p.rows,p.cols,p.left.natPower a p.rows,p.right.natPower a p.cols,p.mat⟩

theorem diagonal (p : Input Γ A B U) (s : Tags Γ g) (a : Can Γ n) :
    let h := fun x => transfer (A x) (g x) (U x)
    Input Γ (fun x => block (g x) (n x) (n x) (A x))
      (fun x => block (h x) (n x) (n x) (B x))
      (fun x => part (g x) (h x) (n x) (early (A x) (U x))) := by
  have u := s.cell a
  have w := (s.transfer p.left p.mat p.rows).cell a
  exact ⟨p.rows.subtype u,p.cols.subtype w,
    p.left.restrict p.rows p.rows u u,p.right.restrict p.cols p.cols w w,
    (p.left.early p.mat p.rows).restrict p.rows p.cols u w⟩

theorem primitive (p : Input Γ A B U) :
    Test Γ fun x => Prescription.relabel Stair.test (A x) (B x) (U x) = true := by
  let A' := fun x => (A x).submatrix (labels (I x)) (labels (I x))
  let B' := fun x => (B x).submatrix (labels (J x)) (labels (J x))
  have q := Stair.primitive_time (A:=A') (B:=B') p.left.numbered p.right.numbered
    p.mat.numbered p.rows.brief p.cols.brief
  exact q.congr fun x => (Stair.test_iff (A' x) (B' x) (array (U x))).symm

end Input

end Reduction

end WilliamsSSE.Paper.Fast
end
