import Paper.IndexProduct

/-! # A quotient can be encoded using only the coordinates at missing periods -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
variable {m N d : ℕ} {A : Mat m m}
open scoped Fin.CommRing

def size (A : Mat m m) (i : Fin N) :=
  if 0 < Periods.count (i.val+1) A then 1 else i.val+1

theorem size_pos (A : Mat m m) (i : Fin N) : 0 < size A i := by
  unfold size
  split <;> omega

def keep (A : Mat m m) (x : SG.Vector N) : (i : Fin N) → Fin (size A i) :=
  fun i => ⟨(x i).val % size A i,Nat.mod_lt _ (size_pos A i)⟩

theorem keep_same {x y : SG.Vector N} (e : keep A x = keep A y) :
    x-y ∈ SG.group A N := by
  rw [← SG.resolve (x-y)]
  apply AddSubgroup.sum_mem
  intro i _
  by_cases p : 0 < Periods.count (i.val+1) A
  · exact SG.phase_mem A i p _
  have h := congrArg Fin.val (congrFun e i)
  have a : x i=y i := by
    apply Fin.ext
    simpa only [keep,size,if_neg p,Nat.mod_eq_of_lt (x i).isLt,
      Nat.mod_eq_of_lt (y i).isLt] using h
  rw [Pi.sub_apply,a,sub_self,map_zero]
  exact AddSubgroup.zero_mem _

def holes (A : Mat m m) (N : ℕ) := ∏ i : Fin N, size A i

theorem missing (A : Mat m m) (N : ℕ) : Nat.card (Values A N) ≤ holes A N := by
  classical
  let f (x : Values A N) := keep A (Quotient.out x)
  have inj : Function.Injective f := by
    intro x y e
    have q := (QuotientAddGroup.eq_zero_iff _).mpr (keep_same e)
    rw [QuotientAddGroup.mk_sub,sub_eq_zero] at q
    exact (Quotient.out_eq x).symm.trans (q.trans (Quotient.out_eq y))
  apply (Nat.card_le_card_of_injective f inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_pi,holes]
  exact le_of_eq (Finset.prod_congr rfl fun _ _ => Fintype.card_fin _)

theorem factorial (A : Mat m m) (N : ℕ) : holes A N ≤ N.factorial := by
  have e : (∏ i : Fin N, (i.val+1)) = N.factorial := by
    rw [← Layers.vectors_card]
    unfold SG.Vector
    rw [Nat.card_eq_fintype_card,Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ => (Fintype.card_fin _).symm
  rw [← e]
  apply Finset.prod_le_prod'
  intro i _
  unfold size
  split <;> omega

end WilliamsSSE.Paper.SplitIndex
end
