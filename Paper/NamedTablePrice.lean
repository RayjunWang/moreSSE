import Paper.NamedBlockPrice

/-! # Computable charges for the whole table of periodic bijections -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

abbrev Table (N : ℕ) (A : Mat m m) (B : Mat n n) :=
  ∀ i : Fin N, Block (i.val+1) A B

@[instance_reducible] def tables (N : ℕ) (A : Mat m m) (B : Mat n n) :
    Fintype (Table N A B) :=
  letI : ∀ i : Fin N, Fintype (Block (i.val+1) A B) := fun i => blocks (i.val+1) A B
  inferInstanceAs (Fintype (∀ i : Fin N, Block (i.val+1) A B))

def passes (t : Table N A B) := decide (∀ i, valid (t i) = true)

theorem passes_iff (t : Table N A B) : passes t=true ↔ ∀ i, valid (t i)=true := by
  rw [passes,decide_eq_true_eq]

noncomputable def unpack (t : Table N A B) (h : passes t=true) : Plan.Match N A B :=
  fun i => applyBlock (t i) ((passes_iff t).mp h i)

theorem all_tables (p : Plan.Match N A B) : ∃ (t : Table N A B) (h : passes t=true),
    unpack t h=p := by
  let t : Table N A B := fun i => pack (p i)
  exact ⟨t,(passes_iff t).mpr (fun i => valid_pack _),funext fun i => arranged (p i)⟩

def tablePrice (t : Table N A B) : SG.Vector N :=
  ∑ i, blockPrice N (t i)

theorem tablePrice_eq (t : Table N A B) (h : passes t=true) :
    tablePrice t=(SG.plan N).value (unpack t h) := by
  apply Finset.sum_congr rfl
  intro i _
  exact blockPrice_eq N (t i) ((passes_iff t).mp h i)

end WilliamsSSE.Paper.Named
end
