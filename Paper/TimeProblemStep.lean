import Paper.TimeProblemCode

/-! # Conditional update of the code using the least transient vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Prescription (Stage Width height total)
namespace Reduction
variable {C D : X → Problem} {d r k : X → ℕ}

theorem Ready.left (p : Ready Γ C) {i : ∀ x, (C x).I} (t : Vertex Γ i) :
    Ready Γ fun x => (C x).left (i x) := p.input.reduceSource t

theorem Ready.right (p : Ready Γ C) {j : ∀ x, (C x).J} (t : Vertex Γ j) :
    Ready Γ fun x => (C x).right (j x) := p.input.reduceTarget t

theorem Ready.step (p : Ready Γ C) : Can Γ fun x => (C x).step.code := by
  let L := fun x => transient (ints (C x).A)
  let R := fun x => transient (ints (C x).B)
  let P := fun x => (L x).Nonempty
  let Q := fun x => (R x).Nonempty
  have u := p.input.left.transientSet p.input.rows
  have v := p.input.right.transientSet p.input.cols
  have e : Test Γ P := p.input.rows.nonempty u
  have f : Test Γ Q := p.input.cols.nonempty v
  apply e.branch
  · let w := Query.incl Γ P
    have a := (p.input.rows.pull w).least (S:=fun y => L (w y)) (u.pull w) fun y => y.property
    exact ((p.pull w).left a).build.congr fun y => by
      have h : (transient (ints (C y).A)).Nonempty := y.property
      rw [Problem.step,dif_pos h];rfl
  let w := Query.incl Γ (fun x => ¬P x)
  apply (f.pull w).branch
  · let z := w.comp (Query.incl _ (fun y => Q (w y)))
    have a := (p.input.cols.pull z).least (S:=fun y => R (z y)) (v.pull z) fun y => y.property
    exact ((p.pull z).right a).build.congr fun y => by
      have h : ¬(transient (ints (C y.val).A)).Nonempty := y.val.property
      have k : (transient (ints (C y.val).B)).Nonempty := y.property
      rw [Problem.step,dif_neg h,dif_pos k];rfl
  exact (p.build.pull (w.comp (.incl _ _))).congr fun y => by
    have h : ¬(transient (ints (C y.val).A)).Nonempty := y.val.property
    have k : ¬(transient (ints (C y.val).B)).Nonempty := y.property
    rw [Problem.step,dif_neg h,dif_neg k];rfl

end Reduction

end WilliamsSSE.Paper.Fast
end
