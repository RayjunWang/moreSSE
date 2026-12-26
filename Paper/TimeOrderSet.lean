import Paper.TimeOrderBlocks

/-! # Finding the least element of a finite set by testing membership -/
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
variable {S : ∀ x, Finset (I x)}

theorem OrderSize.nonempty (r : OrderSize Γ I) (p : Probe Γ (fun x i => i ∈ S x)) :
    Test Γ fun x => (S x).Nonempty := by
  have u : Probe Γ (fun x i => i ∉ S x) := by
    intro Y Δ v i a
    exact (p v a).not
  exact (r.all u).not.congr fun _ => by simp [Finset.Nonempty]

theorem OrderSize.least (r : OrderSize Γ I) (p : Probe Γ (fun x i => i ∈ S x))
    (h : ∀ x, (S x).Nonempty) : Vertex Γ (fun x => (S x).min' (h x)) := by
  apply r.spec
  intro Y Δ v i a
  have q : Test Δ fun y => ∀ j, j ∈ S (v y) → ¬ j < i y := by
    apply (r.pull v).all
    intro Z Θ w j b
    exact (p (v.comp w) b).imp (b.lt (a.pull w)).not
  refine ((p v a).and q).congr fun y => ?_
  constructor
  · rintro ⟨u,t⟩
    exact le_antisymm (min'_le _ _ u) (le_of_not_gt (t _ (min'_mem _ _)))
  · intro e
    dsimp only at e
    rw [← e]
    exact ⟨min'_mem _ _,fun _ u => (min'_le _ _ u).not_gt⟩

theorem Access.pred (p : Access Γ fun x => ints (A x)) (r : OrderSize Γ I)
    (s : Vertex Γ i) :
    Probe Γ (fun x j => j ∈ predecessors (ints (A x)) (i x)) := by
  intro Y Δ v j t
  have q : Test Δ fun y => ∃ k < Fintype.card (I (v y)),
      0 < (ints (A (v y))^k) (j y) (i (v y)) := by
    apply (r.pull v).brief.some_lt
    intro Z Θ w k a h
    have b : Brief Θ k := ⟨a,(r.brief.short.pull (v.comp w)).mono fun z => (h z).le⟩
    exact (Signed.lit 0).lt (((p.pull (v.comp w)).pow b
      (r.pull (v.comp w))).get (t.pull w) (s.pull (v.comp w)))
  exact q.congr fun _ => by simp [predecessors]

end Reduction

end WilliamsSSE.Paper.Fast
end
