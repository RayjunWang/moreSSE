import Paper.XiPermutation

/-! # Permutation matrices realize the scalar character of their sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

theorem swap_det {x y : ι} (h : x≠y) : ((Equiv.swap x y).permMatrix R).det= -1 := by
  simp [Equiv.Perm.sign_swap h]

variable [NumberField K]

theorem Reflects.swap (hn : 0<N) (z : (a:K)≠0) {x y : ι} (h : x≠y) :
    Reflects N a ((Equiv.swap x y).permMatrix (𝓞 K)) := by
  let X := (Equiv.swap x y).permMatrix (𝓞 K)
  have t : X.det*(-1) = a^0 := by rw [swap_det h];simp
  refine ⟨⟨0,-1,t⟩,?_⟩
  apply column_rule (s:=integral_matrix t) (f:=differenceMap (𝓞 K) x y) hn
    (difference_onto h) z t
  · intro v
    change clock ι a v x - clock ι a v y = a * (v x-v y)
    rw [clock_apply,clock_apply,mul_sub]
  · intro v
    rw [swap_det h]
    exact swap_quotient x y v
  exact fun _ e => swap_fixed e

theorem Reflects.permutation (hn : 0<N) (z : (a:K)≠0) (σ : Equiv.Perm ι) :
    Reflects N a (σ.permMatrix (𝓞 K)) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [permMatrix_one]
    refine ⟨⟨0,1,by rw [det_one,one_mul,pow_zero]⟩,?_⟩
    rw [evaluate_one,det_one,RingOfIntegers.coe_eq_algebraMap (1 : 𝓞 K),map_one]
    exact (xi_one hn a.2).symm
  | swap_mul f x y h ih =>
    rw [permMatrix_mul]
    exact ih.mul hn z (.swap hn z h)

end WilliamsSSE.Paper.LatticeCharacter
end
