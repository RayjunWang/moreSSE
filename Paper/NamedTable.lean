import Paper.NamedClosed

/-! # Finite computation of the character subgroup of the ordered stationary actions -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

def entries (r : Reader N) (A : Mat m m) : Finset (SG.Vector N) :=
  insert (r.clock A) (Finset.univ.filter fun u => scan r A A (horizon A) (fun v => decide (u=v)))

theorem entries_mem (r : Reader N) (A : Mat m m) : generated (entries r A) ≤ imageGroup A N := by
  apply least
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|e
  · rw [r.exact_clock]
    exact clock_mem A N
  obtain ⟨t,g,w⟩ := scan_sound r (Finset.mem_filter.mp e).2
  exact (of_decide_eq_true w : v=t).symm ▸ g

theorem contains (r : Reader N) (A : Mat m m) :
    Includes A N (horizon A) (generated (entries r A)) := by
  classical
  refine includes_scan r (initial (Finset.mem_insert_self ..)) ?_
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨x,y,g,p⟩ := (scan_iff r _).mp h
  apply of_decide_eq_true p
  apply initial
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact (scan_iff r _).mpr ⟨x,y,g,decide_eq_true rfl⟩

theorem computes_group (r : Reader N) (a : PrimitiveGraph A) :
    generated (entries r A) = imageGroup A N := by
  apply le_antisymm (entries_mem r A)
  exact fun _ h => upper a (ready a) (contains r A) h

end WilliamsSSE.Paper.Named
end
