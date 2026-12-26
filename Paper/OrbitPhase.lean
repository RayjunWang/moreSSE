import Paper.OrbitNormal

/-! # The scalar test on integral matrices with a primitive returned phase -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}

def phaseCost (d e m n : ℕ) := scalarCost e d m (dataCost e d m n (weightCost e m))

theorem phase_test (p : Normal P r w x j) (h : ∀ i j, P i j ≤ m)
    (s : ∀ i j, 0 < (P^q) i j) (hA : ∀ i j, A i j ≤ m) (hy : ∀ i, (y i).natAbs ≤ n)
    (v : phaseCost (Fintype.card I) (Fintype.card J) m n ≤ k)
    (t : Rising (scalarSeq A y ι w r) N) :
    let f := scalarSeq A y ι w r
    (inspect f (Fintype.card I) ↔ ∃ i ≥ N, 0 < f i) ∧
    (inspect f (Fintype.card I) →
      ∃ i, N ≤ i ∧ i ≤ waiting k (Fintype.card I)*(N+1) ∧ margin k ≤ f i) := by
  have tx := line_eigen p.eigen h
  have tx' : 1 ≤ ‖(r:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact p.weight.rate.trans (le_abs_self _)
  have nz : (r:ℂ) ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le tx')
  obtain ⟨z,tz,b,e⟩ := normal_row p h s ι
  have g := conversion A y ι w r
  have u : ∀ i, Rep (line x) (arg y i) n := fun i => Rep.integer _ _ (hy i)
  have a := record (int_height hA) u e b tz tx nz (line_ne p) g
  exact observation (int_height hA) a tx tx' g v t

end WilliamsSSE.Paper.Orbit
end
