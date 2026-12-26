import Paper.LyapApprox

/-! # Error propagation through the solution and its leading minors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder
variable {V : Square k ℤ} {v' : ℤ}

def solDegree (e k : ℕ) := opDegree e k + opDegree e k
def solCost (d k m : ℕ) := multCost d (opCost d k m)

theorem solution_approx (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m)
    (i j : Fin k) :
    Approx x h D (solution δ U i j) (solution v' V i j) (solDegree e k)
      (solCost (Fintype.card I) k m) := by
  have s := Approx.cramer a.pos (linear_approx a p) (rhs_approx a) (i,j)
  simp only [Place,Fintype.card_prod,Fintype.card_fin] at s
  exact (op_approx a p).mul s

def leading (X : Square k R) (n : ℕ) (g : n ≤ k) :=
  (X.submatrix (Fin.castLE g) (Fin.castLE g)).det

def leadCost (d k m n : ℕ) := detCost (d+2) n (solCost d k m)

theorem leading_approx (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m)
    (n : ℕ) (g : n ≤ k) :
    Approx x h D (leading (solution δ U) n g) (leading (solution v' V) n g) (solDegree e k*n)
      (leadCost (Fintype.card I) k m n) := by
  unfold leading
  simpa only [Fintype.card_fin,leadCost] using
    Approx.det a.pos (Z:=(solution δ U).submatrix (Fin.castLE g) (Fin.castLE g))
      (U:=(solution v' V).submatrix (Fin.castLE g) (Fin.castLE g))
      (fun i j => solution_approx a p (Fin.castLE g i) (Fin.castLE g j))

end WilliamsSSE.Paper.PerronTest
end
