import Paper.TimeRow

/-! # Column triangularization, with exact recovery of the original column lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset
namespace ColumnBasis
variable {r m l k t j D : ℕ}
variable {C : Wide r m} {B : Pivot.Z r m} {p : Fin r} {v : Fin (r+m)}

def stages (D : ℕ) (B : Pivot.Z r m) : ℕ → Wide r m
  | 0 => initial D B
  | k+1 => if h : k<r then row D (stages D B k) ⟨k,h⟩ (r+m) else stages D B k

theorem stages_ok (d : 0<D) (B : Pivot.Z r m) (e : k≤r) :
    Ready D k (stages D B k) ∧ lattice (stages D B k)=lattice (initial D B) := by
  induction k with
  | zero => exact ⟨initial_ready d _,rfl⟩
  | succ k ih =>
    obtain ⟨t,r₀⟩ := ih (by omega)
    rw [stages.eq_2,dif_pos (show k<r from e)]
    have b := next_row (p:=⟨k,e⟩) t d
    exact ⟨b.1,b.2.trans r₀⟩

def firstBlock (C : Wide r m) := C.submatrix id (slot m)

theorem Done.firstSpan (u : Done r C) : lattice (firstBlock C) = lattice C := by
  apply le_antisymm
  · apply le_of_cols
    exact fun i => has_col C (slot m i)
  apply le_of_cols
  intro j
  by_cases e : j.val < r
  · have w : j = slot m (⟨j.val,e⟩ : Fin r) := Fin.ext rfl
    rw [w];exact has_col (firstBlock C) ⟨j.val,e⟩
  have z : C.col j=0 := funext fun i => u.zero i j i.isLt (by omega)
  rw [z];exact Submodule.zero_mem _

theorem Done.nonsingular (u : Done r C) : (firstBlock C).det ≠ 0 := by
  have b : (firstBlock C).IsLowerTriangular := by
    intro i j e
    exact u.zero i (slot m j) i.isLt e
  rw [Matrix.det_of_isLowerTriangular _ b]
  exact prod_ne_zero_iff.mpr fun i _ => (u.pos i i.isLt).ne'

def triangular (D : ℕ) (B : Pivot.Z r m) := firstBlock (stages D B r)

theorem triangular_correct (d : 0<D) (h : Reserve D 0 B) :
    (triangular D B).det ≠ 0 ∧ lattice (triangular D B)=lattice B := by
  obtain ⟨w,e⟩ := stages_ok d B le_rfl
  exact ⟨w.done.nonsingular,w.done.firstSpan.trans (e.trans (initial_span h))⟩

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
