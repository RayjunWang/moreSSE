import Paper.PerronNormalized

/-!
# Integer columns after applying a nonnegative matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.Components Williams.PositiveDelay Matrix Filter Topology
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Perron (realM realM_pow Both other)
variable {m n : ℕ} {A : Mat m m} {B : Mat n n} {r s : ℝ}
  {x y : Fin m → ℝ} {u v : Fin n → ℝ}

def toReal (v : Column m) : Fin m → ℝ := fun i => (v i : ℝ)

theorem cast_product (A : Mat m m) (v : Column m) :
    toReal (ints A *ᵥ v) = realM A *ᵥ toReal v := by
  funext i
  simp [toReal,Matrix.mulVec,dotProduct,ints,realM]

def dot (y : Fin m → ℝ) : Column m →ₗ[ℤ] ℝ where
  toFun v := y ⬝ᵥ toReal v
  map_add' a b := by simp [toReal,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' z a := by
    simp only [toReal,dotProduct,Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,
      RingHom.id_apply,Int.cast_id,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

namespace PerronPair

theorem left_power (h : PerronPair A r x y) (k : ℕ) :
    y ᵥ* realM (A^k) = r^k • y := by
  rw [← realM_pow]
  induction k with
  | zero => rw [pow_zero,pow_zero,vecMul_one,one_smul]
  | succ k ih =>
    rw [pow_succ,← Matrix.vecMul_vecMul,ih,smul_vecMul,h.left,smul_smul,pow_succ]

theorem scale (h : PerronPair A r x y) (k : ℕ) (z : Column m) :
    dot y (ints (A^k) *ᵥ z) = r^k * dot y z := by
  change y ⬝ᵥ toReal (ints (A^k) *ᵥ z) = _
  rw [cast_product,dotProduct_mulVec,h.left_power,smul_dotProduct]
  rfl

end PerronPair

end WilliamsSSE.Paper.Stationary
end
