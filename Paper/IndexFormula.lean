import Paper.IndexMissing
import Paper.ObstructionGroup

/-! # The product formula in intrinsic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
variable {m N d : ℕ} {A : Mat m m}
open scoped Fin.CommRing

def absent (A : Mat m m) (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i => 2 ≤ i.val+1 ∧ Periods.count (i.val+1) A = 0

theorem holes_eq (A : Mat m m) (N : ℕ) :
    holes A N = ∏ i ∈ absent A N, (i.val+1) := by
  rw [holes,absent,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  unfold size
  split_ifs <;> omega

theorem card (A : Mat m m) (p : 0 < N) :
    Nat.card (Obstruction.Values p A) = Nat.card (Values A N) :=
  AddSubgroup.index_map_equiv (SG.group A N) (Obstruction.read p)

theorem formula (a : PrimitiveGraph A) (p : 0 < N) (h : SG.Tail A N) :
    Nat.card (Partners.Fibre A) * (subgroup A N).index =
        Nat.card (Obstruction.Values p A) ∧
    Nat.card (Obstruction.Values p A) ≤ ∏ i ∈ absent A N, (i.val+1) ∧
    (∏ i ∈ absent A N, (i.val+1)) ≤ N.factorial := by
  rw [card A p,← holes_eq]
  exact ⟨product a h,missing A N,factorial A N⟩

end WilliamsSSE.Paper.SplitIndex
end
