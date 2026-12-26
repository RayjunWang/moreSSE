import Paper.LyapMinors

/-! # The scaled operator and its right-hand side on integer approximations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder
variable {V : Square k ℤ} {v' : ℤ}

def multCost (d m : ℕ) := (d+2)*m*m
def linCost (d m : ℕ) := multCost d m + multCost d m

omit [Fintype J] in
theorem Approx.id_entry [DecidableEq J] (p : Approx x h D z u e m) (i j : J) :
    Approx x h D ((z • (1 : Matrix J J ℂ)) i j) ((u • (1 : Matrix J J ℤ)) i j) e m := by
  by_cases g : i = j
  · subst j
    simpa using p
  simpa [Matrix.one_apply,g] using Approx.zero x D e m p.pos

theorem Approx.square (p : Approx x h D z u e m) :
    Approx x h D (z^2) (u^2) (e+e) (multCost (Fintype.card I) m) := by
  rw [sq,sq]
  exact p.mul p

theorem linear_approx (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m)
    (i j : Place k) : Approx x h D (linear δ U i j) (linear v' V i j) (e+e)
      (linCost (Fintype.card I) m) := by
  rw [linear,linear,Matrix.sub_apply,Matrix.sub_apply,quadratic,quadratic,of_apply,of_apply]
  exact (a.square.id_entry i j).sub ((p j.1 i.1).mul (p j.2 i.2))

theorem rhs_approx (a : Approx x h D δ v' e m) (i : Place k) :
    Approx x h D (rhs δ k i) (rhs v' k i) (e+e) (linCost (Fintype.card I) m) :=
  (a.square.id_entry i.1 i.2).up (Nat.le_add_right _ _)

def opDegree (e k : ℕ) := (e+e)*(k*k)
def opCost (d k m : ℕ) := detCost (d+2) (k*k) (linCost d m)

theorem op_approx (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m) :
    Approx x h D (linear δ U).det (linear v' V).det (opDegree e k)
      (opCost (Fintype.card I) k m) := by
  simpa only [Place,Fintype.card_prod,Fintype.card_fin,opDegree,opCost] using
    Approx.det a.pos (linear_approx a p)

end WilliamsSSE.Paper.PerronTest
end
