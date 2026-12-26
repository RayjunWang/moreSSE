import Paper.Minors

/-! # A bordered minor identity without division -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t : ℕ}
abbrev Z (m n : ℕ) := Matrix (Fin m) (Fin n) ℤ

theorem border {C : Z k k} {b : Z k 1} {v : Z 1 k} {a : Z 1 1}
    (h : C.det ≠ 0) (e : (fromBlocks C b v a).det = 0) :
    (v * C.adjugate * b) 0 0 = C.det * a 0 0 := by
  let Q := fromBlocks (1 : Z k k) (-(C.adjugate * b)) (0 : Z 1 k) (C.det • (1 : Z 1 1))
  have eq : (fromBlocks C b v a * Q).det = 0 := by rw [det_mul,e,zero_mul]
  have z : C * -(C.adjugate * b) + b * (C.det • (1 : Z 1 1)) = 0 := by
    rw [Matrix.mul_neg,← Matrix.mul_assoc,mul_adjugate,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,neg_add_cancel]
  unfold Q at eq
  rw [fromBlocks_multiply,z,Matrix.mul_one,Matrix.mul_zero,add_zero,
    det_fromBlocks_zero₁₂,det_fin_one,Matrix.mul_neg,← Matrix.mul_assoc,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul] at eq
  exact (neg_add_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left h))

def attainable (Y : Z m n) (k : ℕ) : Prop :=
  ∃ u : Fin k → Fin m, ∃ v : Fin k → Fin n, (Y.submatrix u v).det ≠ 0

theorem size (Y : Z m n) (h : attainable Y k) : k ≤ m := by
  obtain ⟨u,v,e⟩ := h
  have inj : Function.Injective u := by
    intro i j he
    by_contra ne
    exact e (det_zero_of_row_eq ne (by ext l; simp [he]))
  simpa using Fintype.card_le_of_injective u inj

theorem maximum (Y : Z m n) :
    ∃ k ≤ m, attainable Y k ∧ ¬attainable Y (k+1) := by
  classical
  let S := (range (m+1)).filter (attainable Y)
  have e : S.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Fin.elim0,Fin.elim0,by rw [det_fin_zero]; decide⟩⟩
  let k := S.max' e
  have h := (mem_filter.mp (S.max'_mem e)).2
  refine ⟨k,size Y h,h,fun g => ?_⟩
  have up := size Y g
  have d : k+1 ≤ k := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩)
  omega

end WilliamsSSE.Paper.Pivot
end
