import Paper.TimeOrderSet
import Paper.TimePeriodTest

/-! # The prescribed vertex representing a class and the order of the components -/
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

theorem Access.representative (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I)
    (s : Vertex Γ i) : Vertex Γ fun x => PositiveDelay.representative (A x) (i x) := by
  refine r.least (S:=fun x => classmates (A x) (i x)) ?_ (fun _ => classmates_ne _ _)
  intro Y Δ v j t
  have q : Test Δ fun y => ∀ z, z ∈ predecessors (ints (A (v y))) (j y) ↔
      z ∈ predecessors (ints (A (v y))) (i (v y)) := by
    apply (r.pull v).all
    intro Z Θ w k b
    exact ((p.pull v).pred (r.pull v) t w b).iff (p.pred r s (v.comp w) b)
  exact q.congr fun _ => by simp only [classmates,mem_filter,mem_univ,true_and,Finset.ext_iff]

theorem Access.levels (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I) :
    Tags Γ fun x => levelNo (A x) := by
  intro Y Δ v i s
  have t := (p.pull v).representative (r.pull v) s
  have q := (r.pull v).count ((p.pull v).pred (r.pull v) s)
  refine ((q.can.mul ((r.brief.pull v).can.add (.lit 1))).add t.can).congr fun _ => ?_
  simp [levelNo]

theorem Input.classes (p : Input Γ A B U) :
    Test Γ fun x => Prescription.classes (Prescription.relabel Stair.test)
      (A x) (B x) (U x) = true := by
  unfold Prescription.classes
  dsimp only
  simp only [allTrue_iff]
  apply p.rows.all
  intro Y Δ v i s
  have q := p.pull v
  have a := q.left.levels q.rows
  have t := (q.left.representative q.rows s).eq s
  have b := a (.id _) s
  have u := q.diagonal a b
  have o : Vertex Δ (fun y => (⟨i y,rfl⟩ :
      Cell (levelNo (A (v y))) (levelNo (A (v y)) (i y)))) :=
    Vertex.mk q.rows (a.cell b) s
  refine (t.imp (u.one o)).congr fun y => ?_
  by_cases e : representative (A (v y)) (i y) = i y <;> simp [e,Query.id]
  rfl

end Reduction

end WilliamsSSE.Paper.Fast
end
