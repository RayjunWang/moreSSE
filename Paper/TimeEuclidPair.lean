import Paper.TimeDilation

/-! # A column exchange with exact Euclidean remainder and bounded lower entries -/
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

def quotient (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :=
  C p (slot m p) / C p v

def remainder (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :=
  C.col (slot m p) - quotient C p v • C.col v

def exchange (D : ℕ) (C : Wide r m) (p : Fin r) (v : Fin (r+m)) : Wide r m :=
  Matrix.of fun i j => if j=slot m p then C i v else
    if j=v then shrink D (p.val+1) (remainder C p v) i else C i j

theorem exchange_pivot (D : ℕ) (C : Wide r m) (p : Fin r) (v : Fin (r+m)) :
    (exchange D C p v).col (slot m p) = C.col v := by
  funext i
  simp [exchange,Matrix.col]

theorem exchange_active (D : ℕ) (C : Wide r m) (z : v≠slot m p) :
    (exchange D C p v).col v = shrink D (p.val+1) (remainder C p v) := by
  funext i
  simp [exchange,Matrix.col,z]

theorem exchange_other {j : Fin (r+m)} (D : ℕ) (C : Wide r m)
    (u : j≠slot m p) (w : j≠v) : (exchange D C p v).col j = C.col j := by
  funext i
  simp [exchange,Matrix.col,u,w]

theorem exchange_keep (e : Keep D (p.val+1) C) (q : C p v ≠ 0) :
    Keep D (p.val+1) (exchange D C p v) := by
  intro i h
  have u : i ≠ p := by omega
  have w : slot m i ≠ v := by
    rintro rfl
    exact q ((congrFun (e i h) p).trans (Pi.single_eq_of_ne u.symm _))
  rw [exchange_other D C (fun a => u (Fin.ext (congrArg (@Fin.val (r+m)) a))) w,e i h]

theorem exchange_span (e : Keep D (p.val+1) C) (z : v≠slot m p) (q : C p v ≠ 0) :
    lattice (exchange D C p v) = lattice C := by
  have t := exchange_keep e q
  have a : C.col v ∈ lattice (exchange D C p v) := by
    rw [← exchange_pivot D C p v]
    exact has_col _ _
  apply le_antisymm
  · apply le_of_cols
    intro j
    by_cases u : j=slot m p
    · rw [u,exchange_pivot]; exact has_col _ _
    by_cases w : j=v
    · rw [w,exchange_active D C z,e.reserve.shrink]
      exact (lattice C).sub_mem (has_col _ _) ((lattice C).smul_mem _ (has_col _ _))
    rw [exchange_other D C u w]
    exact has_col _ _
  apply le_of_cols
  intro j
  by_cases u : j=slot m p
  · rw [u]
    have h := has_col (exchange D C p v) v
    rw [exchange_active D C z,t.reserve.shrink,remainder] at h
    simpa only [sub_add_cancel] using (lattice (exchange D C p v)).add_mem h
      ((lattice (exchange D C p v)).smul_mem (quotient C p v) a)
  by_cases w : j=v
  · rw [w]; exact a
  rw [← exchange_other D C u w]
  exact has_col _ _

end ColumnBasis

end WilliamsSSE.Paper.Fast
end
