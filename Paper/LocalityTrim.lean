import Paper.LocalitySpan

/-! # Deleting rows or columns that vanish outside a retained set -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
variable {J : Type} [Fintype J] [DecidableEq J] {t : J → ℤ} {n : ℕ}
  {R : Matrix I J ℤ} {S T' : Matrix J I ℤ} {F G : Block J} {x y : J → M}
  {l : I ↪ J} {o : Fin m ≃ I} {p : Fin n ≃ J}

def Rows (l : I ↪ J) (F : Block J) := ∀ i, (∀ k, l k ≠ i) → ∀ j, F i j = 0
def Columns (l : I ↪ J) (F : Block J) := ∀ j, (∀ k, l k ≠ j) → ∀ i, F i j = 0

abbrev pick (l : I ↪ J) := (1 : Block J).submatrix id l
abbrev put (l : I ↪ J) := (1 : Block J).submatrix l id

omit [DecidableEq I] [Fintype J] in
theorem expand_rows (h : Rows l F) : pick l * F.submatrix l id = F := by
  ext i j
  by_cases e : ∃ k, l k=i
  · obtain ⟨k,rfl⟩ := e
    rw [Matrix.mul_apply,Finset.sum_eq_single k] <;> simp +contextual [pick,Ne.symm]
    rw [Matrix.one_apply,if_pos (show id (l k) = l k from rfl),one_mul]
  have ne : ∀ k, l k ≠ i := fun k a => e ⟨k,a⟩
  simp [pick,Matrix.mul_apply,fun k => (ne k).symm,h i ne]

omit [DecidableEq I] [Fintype J] in
theorem expand_cols (h : Columns l F) : F.submatrix id l * put l = F := by
  ext i j
  by_cases e : ∃ k, l k=j
  · obtain ⟨k,rfl⟩ := e
    rw [Matrix.mul_apply,Finset.sum_eq_single k] <;> simp +contextual [put]
    rw [Matrix.one_apply,if_pos (show l k = id (l k) from rfl),mul_one]
  have ne : ∀ k, l k ≠ j := fun k a => e ⟨k,a⟩
  simp [put,Matrix.mul_apply,ne,h j ne]

omit [Fintype I] [DecidableEq I] in
theorem cut_rows (l : I ↪ J) (F : Block J) :
    F.submatrix l id * pick l = F.submatrix l l :=
  Matrix.mul_submatrix_one (Equiv.refl J) l _

omit [Fintype I] [DecidableEq I] in
theorem cut_cols (l : I ↪ J) (F : Block J) :
    put l * F.submatrix id l = F.submatrix l l :=
  Matrix.one_submatrix_mul l (Equiv.refl J) _

omit [Fintype I] [DecidableEq I] in
theorem pick_labels (l : I ↪ J) (x : J → M) :
    Marks.cols x (cm (pick l)) = x ∘ l := by
  funext i
  simp [Marks.cols,Marks.ev,cm,pick,Matrix.one_apply]

omit [DecidableEq I] [Fintype J] in
theorem put_labels (h : ∀ j, (∀ k, l k ≠ j) → x j = 0) :
    Marks.cols (x ∘ l) (cm (put l)) = x := by
  funext i
  by_cases e : ∃ k, l k=i
  · obtain ⟨k,rfl⟩ := e
    simp only [Marks.cols,Marks.ev]
    rw [Finset.sum_eq_single k] <;> simp +contextual [cm,put]
    rw [Matrix.one_apply,if_pos (show l k = id (l k) from rfl),Int.cast_one,one_smul]
  have ne : ∀ k, l k ≠ i := fun k a => e ⟨k,a⟩
  simp [Marks.cols,Marks.ev,cm,put,ne,h i ne]

end WilliamsSSE.Paper.Locality
end
