import Paper.PosLagReverse
import Paper.FormsBits

/-! # Small integer inner inverses on arbitrary finite index sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Matrix WilliamsSSE.Filtered Williams.PositiveDelay
open WilliamsSSE.Linear (Height)
variable {I J Z : Type} [Fintype I] [Fintype J] {m n q k r d a b : ℕ}
  {X : Matrix I J ℤ} {Y : Matrix J I ℤ}

theorem small_pivot (h : Height X (2^a)) :
    ∃ Y : Matrix J I ℤ, ∃ d : ℤ, d ≠ 0 ∧ X*Y*X=d • X ∧
      Height Y (2^Pivot.inverseBits (Fintype.card I) a) ∧
      Forms.Fits d.natAbs ((Fintype.card I+a)*Fintype.card I) := by
  let e := Fintype.equivFin I
  let f := Fintype.equivFin J
  have g : Pivot.Small a (X.submatrix e.symm f.symm) := by
    intro i j
    have p := h (e.symm i) (f.symm j)
    rw [← Int.natCast_natAbs] at p
    exact_mod_cast p
  obtain ⟨Y,d,t⟩ := PosLag.choose_pivot g
  refine ⟨Y.submatrix f e,d,t.nonzero,?_,?_,t.denominator⟩
  · have v := congrArg (fun M => (M : Pivot.Z (Fintype.card I) (Fintype.card J)).submatrix e f) t.scaled
    change (X.submatrix e.symm f.symm * Y * X.submatrix e.symm f.symm).submatrix e f =
      d • (X.submatrix e.symm f.symm).submatrix e f at v
    rw [submatrix_mul _ _ e e f e.bijective,submatrix_mul _ _ e f e f.bijective] at v
    simp only [submatrix_submatrix,Equiv.symm_comp_self,submatrix_id_id] at v
    exact v
  intro i j
  rw [submatrix_apply,← Int.natCast_natAbs]
  exact_mod_cast t.small (f i) (e j)

theorem positive_pivot (h : Height X (2^a)) :
    ∃ Y : Matrix J I ℤ, ∃ d : ℕ, 0<d ∧ X*Y*X=d • X ∧
      Height Y (2^Pivot.inverseBits (Fintype.card I) a) ∧
      Forms.Fits d ((Fintype.card I+a)*Fintype.card I) := by
  obtain ⟨Y,d,h₁,h₂,h₃,h₄⟩ := small_pivot h
  rcases lt_or_gt_of_ne h₁ with p | p
  · refine ⟨-Y,d.natAbs,by omega,?_,?_,h₄⟩
    · rw [Matrix.mul_neg,Matrix.neg_mul,h₂,← neg_smul,show -d=(d.natAbs:ℤ) by omega,
        natCast_zsmul]
    intro i j;rw [Matrix.neg_apply,abs_neg];exact h₃ _ _
  exact ⟨Y,d.natAbs,by omega,by rw [h₂,show d=(d.natAbs:ℤ) by omega,natCast_zsmul,Int.natAbs_natCast],h₃,h₄⟩

end WilliamsSSE.Paper.StableOrder
end
