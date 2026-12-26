import Paper.XiKernel
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Taking an integral matrix over an order to its additive operator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

def operator (C : Matrix ι ι R) : End ℤ (ι → R) :=
  (Matrix.toLin' C).restrictScalars ℤ

theorem operator_apply (C : Matrix ι ι R) (x : ι → R) : operator C x=C *ᵥ x := rfl

theorem operator_one : operator (1 : Matrix ι ι R)=1 :=
  LinearMap.ext fun x => one_mulVec x

theorem operator_mul (C D : Matrix ι ι R) : operator (C*D)=operator C*operator D :=
  LinearMap.ext fun x => (mulVec_mulVec x C D).symm

def clock (ι : Type) [DecidableEq ι] [Fintype ι] (r : R) : End ℤ (ι → R) :=
  operator (r • (1 : Matrix ι ι R))

theorem clock_apply (r : R) (x : ι → R) (i : ι) : clock ι r x i=r * x i := by
  rw [clock,operator_apply,smul_mulVec,one_mulVec]
  rfl

theorem clock_comm (r : R) (C : Matrix ι ι R) :
    clock ι r * operator C=operator C * clock ι r := by
  rw [clock,← operator_mul,← operator_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

theorem clock_pow (r : R) (k : ℕ) : (clock ι r)^k=clock ι (r^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,clock,one_smul,operator_one]
  | succ k ih =>
    rw [pow_succ,pow_succ,ih,clock,clock,clock,← operator_mul,Matrix.smul_mul,
      one_mul,smul_smul]

end WilliamsSSE.Paper.LatticeCharacter
end
