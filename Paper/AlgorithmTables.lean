import Paper.AlgorithmStability

/-! # The finite moment test with materialized tables and Cramer numerators -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def rank (d D h N e m : ℕ) (v : ℕ → ℤ) :=
  ((range (N+1)).filter (fun k =>
    nonzero h D (e*k) (tableCost d k m) (IntegralDet.eval (table v 0 k)))).sup id

theorem rank_eq (d D h N e m : ℕ) (v : ℕ → ℤ) :
    rank d D h N e m v = rankTest d D h N e m v := by
  simp only [rank,rankTest,IntegralDet.eval_eq]

def ratio (d D h e m k : ℕ) (s : ℤ) (v : ℕ → ℤ) :=
  isPositive h D (e*(k+1)+e*(k+1)) (multCost d (tableCost d (k+1) m))
    (IntegralDet.eval (border v k v) * IntegralDet.eval (border v k (fun _ => s)))

theorem ratio_eq (d D h e m k : ℕ) (s : ℤ) (v : ℕ → ℤ) :
    ratio d D h e m k s v = ratioTest d D h e m k s v := by
  simp only [ratio,ratioTest,IntegralDet.eval_eq]

def stableAt (d D h e m k : ℕ) (v : ℕ → ℤ) :=
  let L := matrix (table v 0 k)
  let U := matrix (table v 1 k * IntegralDet.adj L)
  stable d D h (e*k) (tableCost d k m) (IntegralDet.eval L) U

theorem stableAt_eq (d D h e m k : ℕ) (v : ℕ → ℤ) :
    stableAt d D h e m k v = stableTable d D h e m k v := by
  simp only [stableAt,stableTable,matrix_eq,IntegralDet.eval_eq,IntegralDet.adj_eq,
    stable_eq,PerronTest.advance]

def assess (d D h N e m : ℕ) (s : ℤ) (v : ℕ → ℤ) :=
  let k := rank d D h N e m v
  decide (¬ stableAt d D h e m k v = true ∨ ratio d D h e m k s v = true)

theorem assess_eq (d D h N e m : ℕ) (s : ℤ) (v : ℕ → ℤ) :
    assess d D h N e m s v = judge d D h N e m s v := by
  simp only [assess,rank_eq,stableAt_eq,ratio_eq,judge]

end WilliamsSSE.Paper.IntegerAlgorithm
