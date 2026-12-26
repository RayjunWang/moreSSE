import Paper.XiInteger

/-! # Clearing the scalar and its inverse in a number field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {R K : Type} [CommRing R] [Field K]
  {n m k N i j : ℕ} {a b c d : K} {v w : SG.Vector N}

theorem Clears.eq (p : Clears a b i) : a^i*b*(a^i*b⁻¹)=a^(0+i+i) := by
  rw [mul_mul_mul_comm,mul_inv_cancel₀ p.nonzero,mul_one,zero_add,pow_add]

def Clears.system (p : Clears a b i) (h : IsIntegral ℤ a) :=
  integral_system p.eq h p.up p.down

theorem Clears.carries (p : Clears a b i) (h : IsIntegral ℤ a) :
    Carries (p.system h) ((action a p.nonzero).scale i) (inclusion K) := by
  have e : (action a p.nonzero).scale i=scalar a (a^i*b) (a^i*b⁻¹) p.eq := by
    simp only [action,System.scale,scalar,map_mul,map_pow]
  rw [e]
  exact integral_carries _ _ _ _

variable [NumberField K]

def Clears.value (p : Clears a b i) (h : IsIntegral ℤ a) (N : ℕ) :=
  (p.system h).character N - i • (p.system h).tick.character N

theorem Clears.delayed (p : Clears a b i) (h : IsIntegral ℤ a) (N : ℕ) :
    Delayed (action a p.nonzero) N (p.value h N) :=
  Delayed.of_lattice (p.carries h) (inclusion_inj K) (inclusion_full K) N

theorem Clears.value_mul (p : Clears a b i) (q : Clears a c j) (h : IsIntegral ℤ a) (N : ℕ) :
    (p.mul q).value h N = p.value h N + q.value h N := by
  have u : ((p.mul q).system h).U = (p.system h).U*(q.system h).U := by
    change Algebra.lmul ℤ (𝓞 K) (integer (p.mul q).up) =
      Algebra.lmul ℤ (𝓞 K) (integer p.up) * Algebra.lmul ℤ (𝓞 K) (integer q.up)
    rw [← map_mul]
    congr 1
    apply RingOfIntegers.ext
    change a^(i+j)*(b*c)=a^i*b*(a^j*c)
    rw [pow_add,mul_mul_mul_comm]
  let A := (p.system h).A
  change theta N A ((p.mul q).system h).U - (i+j) • theta N A A =
    (theta N A (p.system h).U - i • theta N A A) +
    (theta N A (q.system h).U - j • theta N A A)
  have t := theta_mul N (p.system h).comm (p.system h).left (q.system h).comm (q.system h).left
  rw [u,add_smul]
  exact (congrArg (· - (i • theta N A A + j • theta N A A)) t).trans (by abel)

end WilliamsSSE.Paper.LatticeCharacter
end
