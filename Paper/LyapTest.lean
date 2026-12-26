import Paper.LyapSolution

/-! # Boolean determinant test for stability, entirely over the integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder
variable {V : Square k ℤ} {v' : ℤ}

theorem Approx.star_eq (a : Approx x h D z u e m) : star z = z := by
  apply Complex.ext
  · simp
  simp [a.real]

theorem Approx.complex_positive (p : Approx x h D z u e m) (a : x ≠ 0)
    (b : threshold (Fintype.card I) D m < h) :
    isPositive h D e m u = true ↔ 0 < z := by
  rw [p.positive a b,Complex.pos_iff,p.real,eq_self,and_true]

theorem transpose_eq (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m)
    (g : δ ≠ 0) (s : U = δ • T) : Tᵀ = Tᴴ := by
  ext i j
  have t := (p j i).star_eq
  rw [s,Matrix.smul_apply,smul_eq_mul,star_mul,a.star_eq,mul_comm _ δ] at t
  exact (mul_left_cancel₀ g t).symm

def stability (d D h e m : ℕ) (v : ℤ) (V : Square k ℤ) :=
  nonzero h D (opDegree e k) (opCost d k m) (linear v V).det &&
    decide (∀ n : Fin (k+1), isPositive h D (solDegree e k*n.val) (leadCost d k m n.val)
      (leading (solution v V) n.val (Nat.le_of_lt_succ n.isLt)) = true)

def Adequate (d D h k m : ℕ) :=
  threshold d D (opCost d k m) < h ∧ ∀ n ≤ k, threshold d D (leadCost d k m n) < h

theorem stability_iff (a : Approx x h D δ v' e m) (p : ∀ i j, Approx x h D (U i j) (V i j) e m)
    (g : δ ≠ 0) (s : U = δ • T) (q : x ≠ 0) (b : Adequate (Fintype.card I) D h k m) :
    stability (Fintype.card I) D h e m v' V = true ↔ Test T := by
  have c := op_approx a p
  rw [stability,Bool.and_eq_true,decide_eq_true_eq,c.nonzero_iff q b.1,
    ← cleared g s (transpose_eq a p g s) c.real]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro t n hn
    exact ((leading_approx a p n hn).complex_positive q (b.2 n hn)).mp (t ⟨n,by omega⟩)
  intro r n
  have hn := Nat.le_of_lt_succ n.isLt
  exact ((leading_approx a p n hn).complex_positive q (b.2 n hn)).mpr (r _ hn)

end WilliamsSSE.Paper.PerronTest
end
