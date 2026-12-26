import Paper.XiHom

/-! # Evaluation of the localized character on an integral triple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {R K : Type} [CommRing R] [Field K]
  {n m k N i j : ℕ} {a b c d : K} {v w : SG.Vector N}

theorem integral_clears (z : a≠0) (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) : Clears a b k := by
  have u : b≠0 := left_ne_zero_of_mul (t ▸ pow_ne_zero k z : b*c≠0)
  refine ⟨u,(p.pow k).mul q,?_⟩
  rw [← t,mul_right_comm,mul_inv_cancel₀ u,one_mul]
  exact r

theorem integral_power (p : IsIntegral ℤ a) (q : IsIntegral ℤ b) (s : IsIntegral ℤ (a^k*b)) :
    integer s=(integer p)^k*integer q := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
  rw [map_mul,map_pow]
  rfl

variable [NumberField K]

theorem xi_integral (hn : 0 < N) (z : a≠0) (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) :
    xi N a b=(integral_system t p q r).character N := by
  let e := integral_clears z t p q r
  let m := integral_system t p q r
  have w : (e.system p).U = m.A^k*m.U := by
    change Algebra.lmul ℤ (𝓞 K) (integer e.up) =
      (Algebra.lmul ℤ (𝓞 K) (integer p))^k * Algebra.lmul ℤ (𝓞 K) (integer q)
    rw [integral_power p q e.up,map_mul,map_pow]
  rw [xi_eq hn p e,Clears.value]
  change theta N m.A (e.system p).U - k • m.tick.character N = m.character N
  rw [w]
  exact sub_eq_iff_eq_add.mpr (m.scale_value N k)

theorem xi_measured (hn : 0 < N) (z : a≠0) (t : b*c=a^k) (p : IsIntegral ℤ a)
    (q : IsIntegral ℤ b) (r : IsIntegral ℤ c) :
    Measured (scalar a b c t) N (xi N a b) := by
  rw [xi_integral hn z t p q r]
  exact .via (integral_carries t p q r) (inclusion_inj K) (inclusion_full K)

theorem xi_read (hn : 0 < N) (a b c : 𝓞 K) (z : (a:K)≠0) (t : b*c=a^k) :
    theta N (Algebra.lmul ℤ (𝓞 K) a) (Algebra.lmul ℤ (𝓞 K) b) = xi N (a:K) (b:K) := by
  have u : (b:K)*(c:K)=(a:K)^k := by
    change algebraMap (𝓞 K) K b * algebraMap (𝓞 K) K c=(algebraMap (𝓞 K) K a)^k
    rw [← map_mul,t,map_pow]
  exact (xi_integral hn z u a.2 b.2 c.2).symm

end WilliamsSSE.Paper.LatticeCharacter
end
