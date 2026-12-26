import Paper.OrbitInside
import Paper.OrbitMultiplier
import Paper.OrbitResidue

/-! # Induction over the number of reachable vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}

theorem restricted (v : I → ℝ)
    (h : ∀ x : ClassAt A i, ∀ j, A x.val j ≠ 0 → ¬(Path A i j ∧ Path A j i) → 0 ≤ v j) :
    realM (inside A i) *ᵥ (v ∘ Subtype.val) ≤ (realM A *ᵥ v) ∘ Subtype.val := by
  intro x
  let u := fun j => Path A i j ∧ Path A j i
  let s := univ.filter u
  let f (j : I) := realM A x.val j * v j
  have e (j : I) : j ∈ s ↔ u j := by simp [s]
  calc
    _ = ∑ j ∈ s, f j := (sum_subtype s e f).symm
    _ ≤ ∑ j, f j := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro j _ g
      change 0 ≤ (A x.val j:ℝ)*v j
      by_cases z : A x.val j = 0
      · simp [z]
      exact mul_nonneg (by positivity) (h x j z (mt (e j).mpr g))
    _ = _ := rfl

def Below (A : Matrix I I ℕ) (y : I → ℤ) (i : I) (N : ℕ) :=
  ∀ j, depth A j < depth A i → ∀ n ≥ N, 0 ≤ iterateColumn A y n j

theorem next_column (A : Matrix I I ℕ) (y : I → ℤ) (t : ℕ) :
    iterateColumn A y (t+1) = realM A *ᵥ iterateColumn A y t := by
  rw [iterateColumn,pow_succ',← mulVec_mulVec,iterateColumn]

theorem Below.subsequence (h : Below A y i N) (g : 0 < p) (t : ℕ) :
    Drift (inside (A^p) i) (phaseAt (A^p) (shifted A y t) Subtype.val) N := by
  intro n w
  rw [phaseAt,phaseAt,next_column]
  apply restricted
  intro x j v q
  rw [residue]
  have e : n ≤ p*n := Nat.le_mul_of_pos_left _ g
  exact h j (class_edge g (x:=x) v q) _ (by omega)

def Return (A : Matrix I I ℕ) (i : I) (p : ℕ) :=
  0 < p ∧ p ≤ Fintype.card I ∧ (A^p) i i ≠ 0

theorem Below.transient (h : Below A y i N) (g : ¬∃ p, Return A i p)
    (w : N+1 ≤ t) : 0 ≤ iterateColumn A y t i := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [next_column]
  apply sum_nonneg
  intro j _
  change 0 ≤ (A i j:ℝ) * iterateColumn A y t j
  by_cases q : A i j = 0
  · simp [q]
  have b := (Path.edge q).lower (fun e => g (edge_return q e))
  exact mul_nonneg (by positivity) (h j b t (by omega))

end WilliamsSSE.Paper.Orbit
end
