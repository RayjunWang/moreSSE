import Paper.TimeHalf

/-! # A pivot in a missing period preserves feasibility -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry toggles)
open WilliamsSSE.Periods Finset
namespace Sweep
variable {N m k : ℕ} {E : Mat m m} {x y u : SG.Vector N} {i : Fin N}
variable {C : Field N}

def sweep (C : Field N) (i : Fin N) (u : SG.Vector N) : Field N :=
  fun j => cancelAt i u (C j)

theorem forward (p : binary C) (b : u+u=0) (i : Fin N) (e : x ∈ span C) :
    x+x=0 ∧ cancelAt i u x ∈ span (sweep C i u) := by
  induction e using AddSubgroup.closure_induction with
  | mem a g =>
    obtain ⟨j,rfl⟩ := g
    exact ⟨p j,generator _ j⟩
  | zero => simp [cancelAt]
  | add a b' _ _ f g =>
    rw [add_add_add_comm,f.1,g.1,zero_add,cancel_add b f.1 g.1]
    exact ⟨rfl,AddSubgroup.add_mem _ f.2 g.2⟩
  | neg a _ g =>
    rw [show -a=a from (eq_neg_of_add_eq_zero_left g.1).symm]
    exact g

theorem sweep_le (e : u ∈ span C) (i : Fin N) : span (sweep C i u) ≤ span C := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨j,rfl⟩
  change cancelAt i u (C j.castSucc) ∈ span C
  unfold cancelAt
  split
  · exact generator _ _
  · exact (span C).sub_mem (generator _ _) e

theorem preserve (p : binary C) (b : u+u=0) (e : u ∈ span C) (i : Fin N) :
    feasible C ↔ feasible (sweep C i u) := by
  constructor
  · exact fun a => (forward p b i a).2
  intro a
  have h := sweep_le e i a
  unfold sweep cancelAt at h
  split at h
  · exact h
  · simpa only [sub_add_cancel,feasible] using (span C).add_mem h e

def testCol (C : Field N) (i j : Fin N) := decide (C j.castSucc i ≠ 0)
def firstCol (C : Field N) (i : Fin N) := (List.finRange N).find? (testCol C i)
def selected (C : Field N) (i : Fin N) : SG.Vector N :=
  match firstCol C i with
  | none => 0
  | some j => C j.castSucc

theorem selected_mem (C : Field N) (i : Fin N) : selected C i ∈ span C := by
  unfold selected
  split
  · exact AddSubgroup.zero_mem _
  · exact generator _ _

theorem selected_binary (p : binary C) (i : Fin N) :
    selected C i + selected C i = 0 := by
  unfold selected
  split
  · exact zero_add _
  · exact p _

theorem active {j : Fin N} (e : C j.castSucc i ≠ 0) : selected C i i ≠ 0 := by
  unfold selected
  cases g : firstCol C i with
  | none =>
    have d := List.find?_eq_none.mp g j (List.mem_finRange _)
    simp [testCol,e] at d
  | some j =>
    have b : testCol C i j = true := List.find?_some g
    exact of_decide_eq_true b

end Sweep

end WilliamsSSE.Paper.Fast
end
