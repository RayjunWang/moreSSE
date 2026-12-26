import Paper.IndexRestriction

/-!
# Divisibility of the class count and the automorphism index
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing
variable {m N d : ℕ} {A : Mat m m}

theorem index_missing (A : Mat m m) (N : ℕ) :
    (projectMissing A N).ker.index = ∏ i ∈ absent A N, (i.val+1) := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (projection_onto A N)]
  rw [Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (MissingGroup A N)) ≃+
    MissingGroup A N).toEquiv]
  exact missing_card A N

theorem missing_divides (A : Mat m m) (N : ℕ) :
    Nat.card (Values A N) ∣ ∏ i ∈ absent A N, (i.val+1) := by
  rw [← index_missing]
  exact AddSubgroup.index_dvd_of_le (ker_missing A N)

theorem factorial_divisible (A : Mat m m) (N : ℕ) :
    (∏ i ∈ absent A N, (i.val+1)) ∣ N.factorial := by
  have h : (∏ i : Fin N, (i.val+1)) = N.factorial := by
    rw [← Layers.vectors_card]
    unfold SG.Vector
    rw [Nat.card_eq_fintype_card,Fintype.card_pi]
    exact Finset.prod_congr rfl fun _ _ => (Fintype.card_fin _).symm
  rw [← h]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun i : Fin N => i.val+1)
    (Finset.subset_univ _)

theorem product_divides (a : PrimitiveGraph A) (h : SG.Tail A N) :
    Nat.card (Partners.Fibre A) * (subgroup A N).index ∣
      ∏ i ∈ absent A N, (i.val+1) := by
  rw [product a h]
  exact missing_divides A N

theorem classes_divide (a : PrimitiveGraph A) (h : SG.Tail A N) :
    Nat.card (Partners.Fibre A) ∣ ∏ i ∈ absent A N, (i.val+1) :=
  dvd_trans (dvd_mul_right _ _) (product_divides a h)

end WilliamsSSE.Paper.SplitIndex
end
