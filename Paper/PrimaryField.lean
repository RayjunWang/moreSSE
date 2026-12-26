import Paper.PrimaryTensor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The primary determinant over a chosen field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap TensorProduct
variable {K M H T : Type} [Field K] [Algebra ℚ K]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup H] [Module ℚ H]
  [AddCommGroup T] [Module ℚ T]
  {A U : End ℚ M} {B V : End ℚ H} {C W : End ℚ T}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {α : K}
variable [FiniteDimensional ℚ M] [FiniteDimensional ℚ H] [FiniteDimensional ℚ T]

scoped instance finiteBase : FiniteDimensional K (K ⊗[ℚ] M) :=
  Module.Finite.of_basis ((Module.finBasis ℚ M).baseChange K)

def primaryDet (α : K) (h : Commute A U) : K :=
  value (offset_commutes α h)

theorem primaryDet_power (α : K) (e : Commute A U) (n : ℕ) :
    primaryDet α (e.pow_right n)=(primaryDet α e)^n := by
  simp only [primaryDet,baseChange_pow]
  exact value_pow (offset_commutes α e) n

theorem primaryDet_mul (α : K) (e : Commute A U) {Y : End ℚ M} (d : Commute A Y) :
    primaryDet α (e.mul_right d)=primaryDet α e * primaryDet α d := by
  simp only [primaryDet,baseChange_mul]
  exact value_mul (offset_commutes α e) (offset_commutes α d)

theorem Exact.extend_det (e : Exact f g) (α : K) (a : Commute A U)
    (b : Commute B V) (c : Commute C W) (p : ∀ x, f (A x)=B (f x))
    (q : ∀ x, g (B x)=C (g x)) (r : ∀ x, f (U x)=V (f x)) (s : ∀ x, g (V x)=W (g x)) :
    primaryDet α b=primaryDet α a*primaryDet α c :=
  (e.extend K).product (offset_commutes α a) (offset_commutes α b) (offset_commutes α c)
    (offset_along α p) (offset_along α q) (extend_along K r) (extend_along K s)

end WilliamsSSE.Paper.Primary
end
