import Paper.LocalityMove

/-! # A constant change of basis on every level of a companion -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}

def copy (H : ℕ) (C : Block I) : Block (Site H I) :=
  flat H I (Matrix.diagonal (fun _ => C))

omit [DecidableEq I] in
theorem is_flat (C : Block I) : Flat height (copy H C) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have t : i = j := by
    by_contra h
    change (Matrix.diagonal (fun _ => C) i j) a b ≠ 0 at e
    simp [h] at e
  exact congrArg Subtype.val t

theorem undo (h : D*C=1) : copy H D * copy H C = 1 := by
  rw [copy,copy,← map_mul,← map_one (flat H I)]
  congr 1
  ext i j : 1
  rw [Matrix.diagonal_mul]
  by_cases e : i=j <;> simp [e,h,Matrix.one_apply]

theorem conjugate (l : C*D=1) (P : Matrix I I Z) :
    copy H C * companion H P * copy H D = companion H (cm C*P*cm D) := by
  rw [copy,copy,companion,companion,line,line,← map_mul,← map_mul]
  apply congrArg (flat H I)
  ext i j : 1
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [form,Matrix.add_apply,down,bank,clip,Matrix.of_apply,lane,
    right_layer,left_layer]
  split_ifs <;> simp [Matrix.mul_add,Matrix.add_mul,l]

omit [DecidableEq I] in
theorem cols_scaled (g : I → M) (s : Z) (V : Matrix I I Z) :
    Marks.cols (s • g) V = s • Marks.cols g V := by
  funext i
  simp only [Marks.cols,Marks.ev,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

omit [DecidableEq I] in
theorem copy_labels (D : Block I) (a : I → M) :
    Marks.cols (labels H a) (cm (copy H D)) = labels H (Marks.cols a (cm D)) := by
  apply slice_ext
  intro i
  rw [copy,slice_cols,Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq,labels_at,labels_at]
    split
    · exact cols_scaled _ _ _
    funext j
    simp [Marks.cols,Marks.ev]
  · intro j _ ne
    rw [Matrix.diagonal_apply_ne _ ne,Delay.cols_zero]
  simp

end WilliamsSSE.Paper.Locality
end
