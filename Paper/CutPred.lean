import Paper.CutWalk

/-! # Computing predecessor sets and the first vertex in a class -/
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

theorem Data.pred (a : Data Γ A η) (e : Index Γ i) (f : Index Γ j) :
    Test Γ fun x => i x ∈ predecessors (ints (A x)) (j x) := by
  have h : Test Γ fun x => ∃ t < m x, 0 < (ints (A x)^t) (i x) (j x) := by
    refine a.order.some_lt ?_
    intro Y Δ v t p _
    exact (Signed.lit 0).lt (((a.table.pull v).pow p (a.order.pull v)).get (e.pull v) (f.pull v))
  exact h.congr fun _ => by simp [predecessors]

theorem Data.classmate (a : Data Γ A η) (e : Index Γ i) (f : Index Γ j) :
    Test Γ fun x => j x ∈ classmates (A x) (i x) := by
  have h : Test Γ fun x => ∀ k, k ∈ predecessors (ints (A x)) (j x) ↔
      k ∈ predecessors (ints (A x)) (i x) := by
    refine a.order.allFin ?_
    intro Y Δ v k p
    exact ((a.pull v).pred p (f.pull v)).iff ((a.pull v).pred p (e.pull v))
  exact h.congr fun _ => by simp [classmates,Finset.ext_iff]

theorem Data.rep (a : Data Γ A η) (e : Index Γ i) :
    Index Γ (fun x => representative (A x) (i x)) := by
  refine a.order.findFin ?_
  intro Y Δ v j f
  have h : Test Δ fun y => ∀ k, k ∈ classmates (A (v y)) (i (v y)) → j y ≤ k := by
    refine (a.order.pull v).allFin ?_
    intro Z Θ w k t
    exact ((a.pull (v.comp w)).classmate (e.pull (v.comp w)) t).imp ((f.pull w).le t)
  refine (((a.pull v).classmate (e.pull v) f).and h).congr fun y => ?_
  unfold representative
  exact ⟨fun q => le_antisymm (min'_le _ _ q.1) (q.2 _ (min'_mem _ _)),
    fun q => q ▸ ⟨min'_mem _ _,fun _ u => min'_le _ _ u⟩⟩

end WilliamsSSE.Paper.Machine
end
