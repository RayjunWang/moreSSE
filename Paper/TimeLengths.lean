import Paper.TimeOrderBlocks

/-! # Computing bounded sets of walk lengths and their maxima -/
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

theorem max_set {S : X → Finset ℕ} (p : Brief Γ n)
    (e : ∀ x i, i ∈ S x → i < n x) (t : Inspect Γ n fun x i => i ∈ S x) :
    Brief Γ fun x => (S x).sup id := by
  classical
  let w (x) (i : Fin (n x)) := if i.val ∈ S x then i.val else 0
  have q : Can Γ fun x => univ.sup (w x) := by
    apply p.supValues
    intro Y Δ v i c
    exact (t v c.can fun _ => Fin.isLt _).ite c.can (.lit 0)
  refine ⟨q.congr fun x => ?_,p.short.mono fun x => Finset.sup_le fun i a => (e x i a).le⟩
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    unfold w
    split
    next a => exact le_sup (f:=id) a
    exact Nat.zero_le _
  refine Finset.sup_le fun i a => ?_
  have u := le_sup (f:=w x) (mem_univ (⟨i,e x i a⟩ : Fin (n x)))
  simp only [w,if_pos a] at u
  exact u

theorem Access.positive (p : Access Γ fun x => ints (A x)) (s : Vertex Γ i) (t : Vertex Γ j) :
    Test Γ (fun x => A x (i x) (j x) ≠ 0) :=
  ((p.get s t).eq (.lit 0)).not.congr fun _ => by simp

theorem Access.walk (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I)
    (s : Vertex Γ i) (t : Vertex Γ j) :
    Brief Γ (fun x => walkLength (A x) (i x) (j x)) := by
  apply max_set (S:=fun x => lengthChoices (A x) (i x) (j x)) r.brief
  · exact fun _ _ h => mem_range.mp (mem_filter.mp h).1
  intro Y Δ v k u h
  have b : Brief Δ k := ⟨u,(r.brief.short.pull v).mono fun y => (h y).le⟩
  have q := ((p.pull v).natPower b (r.pull v)).positive (s.pull v) (t.pull v)
  exact q.congr fun y => by simp [lengthChoices,h y]

theorem Access.phaseLabels (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I)
    (s : Vertex Γ i) (a : Can Γ k) :
    Tags Γ (fun x => label (A x) (i x) (k x)) := by
  intro Y Δ v j t
  exact ((p.pull v).walk (r.pull v) (s.pull v) t).can.mod (a.pull v)

end Reduction

end WilliamsSSE.Paper.Fast
end
