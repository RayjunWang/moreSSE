import Paper.Cofactors

/-! # Verification of the triangular matrix built from selected minors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Minors
open Matrix Finset

variable {r : ℕ} {J : Type} {Z : Matrix (Fin r) J ℤ} {g : ℕ → ℤ}

/-- A common divisor of the minors at every row prefix. -/
structure Divisors (Z : Matrix (Fin r) J ℤ) (g : ℕ → ℤ) : Prop where
  start : g 0 = 1
  nz : ∀ k, k ≤ r → g k ≠ 0
  divides : ∀ k (h : k ≤ r), Minors.divides (rows Z h) (g k)

/-- Only the selected minors and their coefficients are required. -/
structure Recipe (Z : Matrix (Fin r) J ℤ) (g : ℕ → ℤ) (i : Fin r) where
  count : ℕ
  select : Fin count → Fin (i.val+1) → J
  coeff : Fin count → ℤ
  sum : ∑ e, coeff e * (minor Z i.isLt (select e)).det = g (i.val+1)

def triangular (v : ∀ i, Recipe Z g i) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun j i => combine Z i.isLt (g i.val) (v i).select (v i).coeff j

theorem below (h : Divisors Z g) (v : ∀ i, Recipe Z g i) (i : Fin r)
    (j : Fin (i.val+1)) :
    g i.val * triangular v (Fin.castLE i.isLt j) i =
      if j = Fin.last i.val then g (i.val+1) else 0 := by
  rw [triangular,Matrix.of_apply,effect_combine _ (h.divides i.val (by omega)),(v i).sum]

theorem is_triangular (h : Divisors Z g) (v : ∀ i, Recipe Z g i) :
    (triangular v).IsLowerTriangular := by
  intro i j e
  change i < j at e
  let t : Fin (j.val+1) := ⟨i.val,by omega⟩
  have ne : t ≠ Fin.last j.val := fun u =>
    (ne_of_lt e) (Fin.ext (congrArg (@Fin.val (j.val+1)) u))
  have p := below h v j t
  rw [if_neg ne] at p
  exact (mul_eq_zero.mp p).resolve_left (h.nz _ j.isLt.le)

theorem on_diagonal (h : Divisors Z g) (v : ∀ i, Recipe Z g i) (i : Fin r) :
    g i.val * triangular v i i = g (i.val+1) := by
  have p := below h v i (Fin.last i.val)
  rw [if_pos rfl] at p
  exact p

theorem telescope (h : Divisors Z g) (v : ∀ i, Recipe Z g i) (k : ℕ) (u : k ≤ r) :
    ∏ i : Fin k, triangular v (Fin.castLE u i) (Fin.castLE u i) = g k := by
  induction k with
  | zero => rw [Fin.prod_univ_zero,h.start]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have a := ih (by omega)
    change (∏ i : Fin k, triangular v (Fin.castLE (by omega) i) (Fin.castLE (by omega) i)) *
      triangular v ⟨k,u⟩ ⟨k,u⟩ = g (k+1)
    rw [a]
    exact on_diagonal h v ⟨k,u⟩

theorem determinant (h : Divisors Z g) (v : ∀ i, Recipe Z g i) :
    (triangular v).det = g r := by
  rw [det_of_isLowerTriangular _ (is_triangular h v)]
  exact telescope h v r le_rfl

theorem triangular_basis [Fintype J] (h : Divisors Z g) (v : ∀ i, Recipe Z g i) :
    basis Z (triangular v) := by
  apply criterion
  · rw [determinant h]
    exact h.nz _ le_rfl
  · intro i
    exact generated_combine i.isLt (v i).select (v i).coeff
  · rw [determinant h]
    exact h.divides r le_rfl

end WilliamsSSE.Paper.Minors
end
