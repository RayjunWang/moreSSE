import Paper.TimeLengths

/-! # Computing the period by the edge test on possible labels -/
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

theorem Tags.edges (p : Tags Γ g) (q : Access Γ fun x => ints (A x))
    (r : OrderSize Γ I) (u : Can Γ k) :
    Test Γ (fun x => followsEdges (A x) (g x) (k x)) := by
  unfold followsEdges
  apply r.all
  intro Y Δ v i s
  apply (r.pull v).all
  intro Z Θ w j t
  exact ((q.pull (v.comp w)).positive (s.pull w) t).imp
    ((p (v.comp w) t).eq (((p v s).add (.lit 1)).pull w |>.mod (u.pull (v.comp w))))

attribute [local instance] Williams.PositiveDelay.edgesDec in
theorem Access.period (p : Access Γ fun x => ints (A x))
    (r : OrderSize Γ I) (s : Vertex Γ i) :
    Brief Γ (fun x => PositiveDelay.period (A x) (i x)) := by
  apply max_set (S:=fun x => candidates (A x) (i x)) (r.brief.add (.lit 1))
  · exact fun _ _ h => mem_range.mp (mem_filter.mp h).1
  intro Y Δ v k u h
  have a := (p.pull v).phaseLabels (r.pull v) (s.pull v) u
  have b := a.edges (p.pull v) (r.pull v) u
  have c := ((Can.lit 0).lt u).and ((a (.id _) (s.pull v)).zero.and b)
  exact c.congr fun y => by
    dsimp only
    rw [candidates,mem_filter,and_iff_right (mem_range.mpr (h y))]
    rfl

theorem Input.one (p : Input Γ A B U) (s : Vertex Γ i) :
    Test Γ fun x => Prescription.one (Prescription.relabel Stair.test)
      (A x) (B x) (U x) (i x) = true := by
  have d := p.left.period p.rows s
  have q := p.left.phaseLabels p.rows s d.can
  exact ((p.power d).diagonal q (.lit 0)).primitive

end Reduction

end WilliamsSSE.Paper.Fast
end
