import Paper.SmallInverse

/-! # A polynomial number of bordered-minor tests for an inner inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Pivot
open Matrix Finset
variable {m n k r t a b : ℕ} {Y : Z m n}

structure Panel (m n : ℕ) where
  k : ℕ
  rows : Fin k → Fin m
  cols : Fin k → Fin n

variable {p : Panel m n}

def Panel.empty (m n : ℕ) : Panel m n := ⟨0,Fin.elim0,Fin.elim0⟩

def Panel.block (p : Panel m n) (Y : Z m n) := Y.submatrix p.rows p.cols

def append (u : Fin k → Fin m) (i : Fin m) : Fin (k+1) → Fin m :=
  Sum.elim u (fun _ : Fin 1 => i) ∘ finSumFinEquiv.symm

def Panel.grow (p : Panel m n) (a : Fin m × Fin n) : Panel m n :=
  ⟨p.k+1,append p.rows a.1,append p.cols a.2⟩

def Panel.next (p : Panel m n) (Y : Z m n) :=
  ((List.finRange m).product (List.finRange n)).find? fun a => decide (((p.grow a).block Y).det ≠ 0)

theorem Panel.extend {a : Fin m × Fin n} (g : p.next Y = some a) :
    ((p.grow a).block Y).det ≠ 0 :=
  by
    unfold Panel.next at g
    have q := List.find?_some g
    exact of_decide_eq_true q

theorem Panel.final (g : p.next Y = none) (i : Fin m) (j : Fin n) :
    ((p.grow (i,j)).block Y).det = 0 := by
  have q := List.find?_eq_none.mp g (i,j) (by simp)
  simpa using q

theorem Panel.size (a : (p.block Y).det ≠ 0) : p.k ≤ m :=
  Pivot.size Y ⟨p.rows,p.cols,a⟩

theorem Panel.border_det (Y : Z m n) (p : Panel m n) (i : Fin m) (j : Fin n) :
    ((p.grow (i,j)).block Y).det =
      (fromBlocks (p.block Y) (Y.submatrix p.rows (fun _ : Fin 1 => j))
        (Y.submatrix (fun _ : Fin 1 => i) p.cols)
        (Y.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))).det := by
  let e : Fin p.k ⊕ Fin 1 ≃ Fin (p.k+1) := finSumFinEquiv
  have t : ((p.grow (i,j)).block Y).submatrix e e =
      fromBlocks (p.block Y) (Y.submatrix p.rows (fun _ : Fin 1 => j))
        (Y.submatrix (fun _ : Fin 1 => i) p.cols)
        (Y.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) := by
    ext (a|a) (b|b) <;> simp [grow,block,append,e]
  rw [← t]
  exact (det_submatrix_equiv_self e ((p.grow (i,j)).block Y)).symm

end WilliamsSSE.Paper.Pivot
end
