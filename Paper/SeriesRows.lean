import Paper.SeriesBanach

/-! # Maximum row sum on a rectangular matrix, with value zero for no rows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Series
open Williams Williams.Rounding Williams.Crossing Filter
open scoped Topology

variable {r b : ℝ} {f : Rounding.S}

open scoped Classical
variable {h : 0 < r} {I J : Type} [Fintype I] [Fintype J]

def rowNorm (A : Matrix I J (disk h)) : ℝ :=
  (insert 0 (Finset.univ.image fun i => ∑ j, ‖A i j‖)).max' (Finset.insert_nonempty _ _)

theorem rowNorm_le (A : Matrix I J (disk h)) :
    rowNorm A ≤ b ↔ 0 ≤ b ∧ ∀ i, ∑ j, ‖A i j‖ ≤ b := by
  rw [rowNorm,Finset.max'_le_iff]
  simp

theorem rowNorm_nonneg (A : Matrix I J (disk h)) : 0 ≤ rowNorm A :=
  ((rowNorm_le A).mp le_rfl).1

theorem sum_le (A : Matrix I J (disk h)) (i : I) : ∑ j, ‖A i j‖ ≤ rowNorm A :=
  ((rowNorm_le A).mp le_rfl).2 i

theorem element_le (A : Matrix I J (disk h)) (i : I) (j : J) :
    ‖A i j‖ ≤ rowNorm A :=
  (Finset.single_le_sum (f:=fun j => ‖A i j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (sum_le A i)

theorem transpose (A : Matrix I J (disk h)) :
    rowNorm A.transpose ≤ Fintype.card I * rowNorm A := by
  refine (rowNorm_le _).mpr ⟨mul_nonneg (by positivity) (rowNorm_nonneg A),?_⟩
  intro j
  calc
    _ ≤ ∑ _i : I, rowNorm A := Finset.sum_le_sum fun i _ => element_le A i j
    _ = _ := by simp [nsmul_eq_mul]

theorem rowNorm_mul {K : Type} [Fintype K]
    (A : Matrix I J (disk h)) (B : Matrix J K (disk h)) :
    rowNorm (A*B) ≤ rowNorm A * rowNorm B := by
  refine (rowNorm_le _).mpr ⟨mul_nonneg (rowNorm_nonneg A) (rowNorm_nonneg B),?_⟩
  intro i
  calc
    _ ≤ ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)
    _ = ∑ j, ‖A i j‖ * (∑ k, ‖B j k‖) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j, ‖A i j‖ * rowNorm B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le B j) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le A i) (rowNorm_nonneg B)

end WilliamsSSE.Paper.Series
end
