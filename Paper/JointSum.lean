import Paper.JointLower
import Mathlib.Data.Matrix.Block

/-! # Diagonal sums of lag certificates with varying state sets -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {X Y : Fin m → Type}
  [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
  {D : ∀ i, Matrix (X i) (X i) ℕ} {T : ∀ i, Matrix (Y i) (Y i) ℕ}
  {L : ∀ i, Matrix (X i) (Y i) ℕ} {W : ∀ i, Matrix (Y i) (X i) ℕ}

def grade (x : Σ i, X i) := x.1.val

def inside (X : Fin m → Type) (i : Fin m) :
    X i ≃ Cell (grade (X:=X)) i.val where
  toFun j := ⟨⟨i,j⟩,rfl⟩
  invFun := fun ⟨⟨k,x⟩,e⟩ => (show k = i from Fin.ext e) ▸ x
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨k,x⟩,e⟩
    have u : k = i := Fin.ext e
    subst k
    rfl

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] in
theorem on_sum (L : ∀ i, Matrix (X i) (Y i) ℕ) :
    Aligned grade grade (blockDiagonal' L) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ t
  by_cases e : i=j
  · exact congrArg Fin.val e
  exact (t (blockDiagonal'_apply_ne L x y e)).elim

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)] in
theorem sum_block (L : ∀ i, Matrix (X i) (Y i) ℕ) (i : Fin m) :
    (matched grade grade i.val (blockDiagonal' L)).submatrix (inside X i) (inside Y i) =
      L i := by
  ext x y
  exact blockDiagonal'_apply_eq L i x y

theorem sum_live (t : ∀ i, Recurrent (D i)) : Recurrent (blockDiagonal' D) := by
  rintro ⟨i,x⟩
  obtain ⟨n,v,w⟩ := t i x
  refine ⟨n,v,?_⟩
  rw [← blockDiagonal'_pow,blockDiagonal'_apply_eq]
  exact w

theorem sum_lag (s : ∀ i, Lag (D i) (T i) (L i) (W i) n) :
    Lag (blockDiagonal' D) (blockDiagonal' T) (blockDiagonal' L) (blockDiagonal' W) n := by
  constructor
  · rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i => (s i).left)
  · rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext fun i => (s i).right)
  · rw [← blockDiagonal'_mul,← blockDiagonal'_pow]
    exact congrArg blockDiagonal' (funext fun i => (s i).first)
  · rw [← blockDiagonal'_mul,← blockDiagonal'_pow]
    exact congrArg blockDiagonal' (funext fun i => (s i).last)

end WilliamsSSE.Paper.Joint
end
