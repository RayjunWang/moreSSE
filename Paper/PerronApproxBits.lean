import Paper.PerronApproxSign
import Paper.OrbitCost

/-! # Polynomial bit cost for a single comparison -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
open WilliamsSSE.Paper.Forms (Fits count twoBit)

def precision (d a b : ℕ) := radBits d b * d + (1+a+b) + 1

theorem sufficient (d : ℕ) (r : Fits D a) (s : Fits m b) :
    threshold d D m < 2^precision d a b := by
  have q : Fits (threshold d D m) (radBits d b * d + (1+a+b)) :=
    ((rad_bits d s).pow d).mul ((twoBit.mul r).mul s)
  rw [precision,pow_succ]
  exact lt_of_le_of_lt q (by
    have : 0 < 2^(radBits d b * d + (1+a+b)) := by positivity
    omega)

theorem Approx.bit_bound (p : Approx x (2^k) D z u e m) (b : Fits m n) :
    Fits u.natAbs (n+k*e) :=
  le_trans p.int_size (b.mul ((show Fits (2^k) k from le_rfl).pow e))

theorem Approx.decide_sign (p : Approx x (2^precision (Fintype.card I) a b) D z u e m)
    (q : x ≠ 0) (r : Fits D a) (s : Fits m b) :
    let h := 2^precision (Fintype.card I) a b
    (isPositive h D e m u = true ↔ 0 < z.re) ∧ (nonzero h D e m u = true ↔ z ≠ 0) ∧
    Fits u.natAbs (b+precision (Fintype.card I) a b*e) :=
  ⟨p.positive q (sufficient _ r s),p.nonzero_iff q (sufficient _ r s),p.bit_bound s⟩

end WilliamsSSE.Paper.PerronTest
end
