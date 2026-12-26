import Paper.OrbitPrincipal
import Paper.PerronApproxSign

/-! # Writing the Lyapunov operator as an ordinary square matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder

abbrev Place (k : ℕ) := Fin k × Fin k
abbrev Square (k : ℕ) (R : Type) := Matrix (Fin k) (Fin k) R

def pack (X : Square k R) (i : Place k) := X i.1 i.2
def unpack (v : Place k → R) : Square k R := of fun i j => v (i,j)

omit [CommRing R] in
theorem pack_unpack (v : Place k → R) : pack (unpack v) = v := rfl

omit [CommRing R] in
theorem pack_injective : Function.Injective (pack (R:=R) (k:=k)) := by
  intro A B t
  exact Matrix.ext fun i j => congrFun t (i,j)

def quadratic (U : Square k R) : Matrix (Place k) (Place k) R :=
  of fun a b => U b.1 a.1 * U b.2 a.2

def linear (δ : R) (U : Square k R) : Matrix (Place k) (Place k) R :=
  δ^2 • (1 : Matrix (Place k) (Place k) R) - quadratic U

def rhs (δ : R) (k : ℕ) := δ^2 • pack (1 : Square k R)

theorem quadratic_mul (U X : Square k R) :
    quadratic U *ᵥ pack X = pack (Uᵀ * X * U) := by
  funext i
  simp only [quadratic,pack,mulVec,dotProduct,Matrix.mul_apply,of_apply,transpose_apply,
    Fintype.sum_prod_type,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem linear_mul (δ : R) (U X : Square k R) :
    linear δ U *ᵥ pack X = pack (δ^2 • X - Uᵀ * X * U) := by
  rw [linear,sub_mulVec,smul_mulVec,one_mulVec,quadratic_mul]
  rfl

theorem linear_equation (a : δ ≠ 0) (f : U = δ • T) (c : Tᵀ = Tᴴ) :
    linear δ U *ᵥ pack X = rhs δ k ↔ lyapunov T X = 1 := by
  rw [f,linear_mul,transpose_smul,c,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← sq,← smul_sub,← lyapunov_eq]
  change pack (δ^2 • lyapunov T X) = pack (δ^2 • (1:Sq k)) ↔ _
  exact pack_injective.eq_iff.trans (smul_right_injective _ (pow_ne_zero 2 a)).eq_iff

end WilliamsSSE.Paper.PerronTest
end
