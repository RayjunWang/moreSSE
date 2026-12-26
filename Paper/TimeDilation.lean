import Paper.TimeColumnSpan

/-! # Adjoining scalar columns and reducing every other column -/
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

def Box (D : ℕ) (C : Wide r m) := ∀ i j, 0 ≤ C i j ∧ C i j ≤ (D : ℤ)

theorem Box.small (b : Box D C) : Pivot.Small D.size C := by
  intro i j
  have q := b i j
  exact (show (C i j).natAbs ≤ D by omega).trans (Nat.lt_size_self _).le

def initial (D : ℕ) (B : Pivot.Z r m) : Wide r m :=
  Matrix.of fun i j => if h : j.val < r then
    (if i.val=j.val then (D:ℤ) else 0) else B i ⟨j.val-r,by omega⟩ % (D:ℤ)

theorem initial_box (d : 0<D) (B : Pivot.Z r m) : Box D (initial D B) := by
  have p : (0 : ℤ) < D := by omega
  intro i j
  simp only [initial,of_apply]
  split
  · split <;> omega
  · exact ⟨Int.emod_nonneg _ p.ne',(Int.emod_lt_of_pos _ p).le⟩

theorem initial_keep (D : ℕ) (B : Pivot.Z r m) : Keep D 0 (initial D B) := by
  intro j _
  funext i
  simp [initial,Matrix.col,slot,Pi.single_apply,Fin.ext_iff]

theorem initial_extra (D : ℕ) (B : Pivot.Z r m) (j : Fin m) :
    (initial D B).col (Fin.natAdd r j) = shrink D 0 (B.col j) := by
  funext i
  simp [initial,Matrix.col,shrink]

theorem initial_span (a : Reserve D 0 B) : lattice (initial D B) = lattice B := by
  apply le_antisymm
  · apply le_of_cols
    intro j
    by_cases e : j.val < r
    · have t : j=slot m (⟨j.val,e⟩ : Fin r) := Fin.ext rfl
      rw [t,initial_keep D B _ (Nat.zero_le _)]
      exact a _ (Nat.zero_le _)
    have t : j = Fin.natAdd r (⟨j.val-r,by omega⟩ : Fin m) := by
      ext; simp;omega
    rw [t,initial_extra,a.shrink]
    exact has_col _ _
  apply le_of_cols
  intro j
  have t := has_col (initial D B) (Fin.natAdd r j)
  rw [initial_extra,(initial_keep D B).reserve.shrink] at t
  exact t

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
