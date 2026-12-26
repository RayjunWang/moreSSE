import Paper.PivotExtend

/-! # Pivot search with at most m successful extensions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t a b : ℕ} {Y : Z m n}
variable {p : Panel m n}

def greedy (Y : Z m n) (p : Panel m n) : ℕ → Panel m n
  | 0 => p
  | k+1 =>
    match p.next Y with
    | none => p
    | some v => greedy Y (p.grow v) k

theorem greedy_done (h : (p.block Y).det ≠ 0) (g : m ≤ p.k+k) :
    ((greedy Y p k).block Y).det ≠ 0 ∧ (greedy Y p k).next Y = none := by
  induction k generalizing p with
  | zero =>
    rw [greedy]
    refine ⟨h,?_⟩
    cases q : p.next Y with
    | none => rfl
    | some v =>
      have t := Panel.size (Panel.extend q)
      change p.k+1 ≤ m at t
      omega
  | succ k ih =>
    rw [greedy]
    split
    · rename_i b; exact ⟨h,b⟩
    · rename_i v b
      exact ih (Panel.extend b) (by change m ≤ p.k+1+k; omega)

def select (Y : Z m n) := greedy Y (Panel.empty m n) m

theorem selected (Y : Z m n) :
    ((select Y).block Y).det ≠ 0 ∧ (select Y).next Y = none := by
  apply greedy_done _ (Nat.le_add_left _ _)
  change (Y.submatrix (Fin.elim0 : Fin 0 → Fin m) (Fin.elim0 : Fin 0 → Fin n)).det ≠ 0
  rw [det_fin_zero]
  decide

theorem local_inverse (h : (p.block Y).det ≠ 0) (g : p.next Y = none) :
    Y * embed p.rows p.cols (p.block Y).adjugate * Y = (p.block Y).det • Y := by
  rw [embed_mul]
  ext i j
  have c := Panel.final g i j
  rw [Panel.border_det] at c
  have q := border h c
  simpa only [Matrix.mul_apply,submatrix_apply,id_eq,Matrix.smul_apply,smul_eq_mul] using q

def selectedInverse (Y : Z m n) :=
  let p := select Y
  (embed p.rows p.cols (p.block Y).adjugate,(p.block Y).det)

theorem chosen (g : Small t Y) :
    (selectedInverse Y).2 ≠ 0 ∧ Y*(selectedInverse Y).1*Y=(selectedInverse Y).2 • Y ∧
      Small (inverseBits m t) (selectedInverse Y).1 ∧ (selectedInverse Y).2.natAbs ≤ 2^((m+t)*m) := by
  have e := selected Y
  have l := Panel.size e.1
  exact ⟨e.1,local_inverse e.1 e.2,minor_bound g l,
    (det_size (g.sub (select Y).rows (select Y).cols) l).trans (Nat.pow_le_pow_right
      (by decide) (Nat.mul_le_mul_left _ l))⟩

end WilliamsSSE.Paper.Pivot
end
