import Paper.IndexFormula

/-!
# A group map recording exactly the missing coordinates
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing
variable {m N d : ℕ} {A : Mat m m}

abbrev MissingGroup (A : Mat m m) (N : ℕ) :=
  (i : ↥(absent A N)) → Fin (i.val.val+1)

def projectMissing (A : Mat m m) (N : ℕ) : SG.Vector N →+ MissingGroup A N where
  toFun v i := v i.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem missing_card (A : Mat m m) (N : ℕ) :
    Nat.card (MissingGroup A N) = ∏ i ∈ absent A N, (i.val+1) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_attach (absent A N) (fun i => i.val+1)

theorem projection_onto (A : Mat m m) (N : ℕ) :
    Function.Surjective (projectMissing A N) := by
  intro w
  refine ⟨fun i => if h : i ∈ absent A N then w ⟨i,h⟩ else 0,?_⟩
  funext i
  change (if h : i.val ∈ absent A N then w ⟨i.val,h⟩ else 0) = w i
  rw [dif_pos i.property]

theorem ker_missing (A : Mat m m) (N : ℕ) :
    (projectMissing A N).ker ≤ SG.group A N := by
  intro x hx
  change projectMissing A N x = 0 at hx
  rw [← SG.resolve x]
  apply AddSubgroup.sum_mem
  intro i _
  by_cases p : 0 < Periods.count (i.val+1) A
  · exact SG.phase_mem A i p _
  have e : x i = 0 := by
    by_cases u : 2 ≤ i.val+1
    · have h : i ∈ absent A N := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,u,Nat.eq_zero_of_not_pos p⟩
      exact congrFun hx ⟨i,h⟩
    apply Fin.ext
    have w := (x i).isLt
    rw [Fin.val_zero]
    omega
  rw [e,map_zero]
  exact AddSubgroup.zero_mem _

end WilliamsSSE.Paper.SplitIndex
end
