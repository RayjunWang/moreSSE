import Paper.FactorLift

/-! # Both diagonal entries are unchanged to twice the precision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence Matrix

theorem square_zero (s : reduce k u = 0) (t : reduce k v = 0) :
    reduce (k+k) (u*v) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  rw [pow_add]
  exact mul_dvd_mul (Phase.divisible s) (Phase.divisible t)

theorem first_eq : pair a 0 0 =
    1-(1-f a*invF a)*((1-f a*invF a)+(f a*p a-x a)) := by
  simp [pair,torus,start,east,south,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.single_apply,one_apply,f]
  ring

theorem first_high : reduce (N+1+(N+1)) (pair a 0 0) = 1 := by
  have h : reduce (N+1) (1-f a*invF a) = 0 := by
    rw [map_sub,map_one,map_mul,invF_low,f,map_sub,map_mul,map_one]
    exact sub_eq_zero.mpr (inverts _ _).symm
  have l : reduce (N+1) (f a*p a-x a) = 0 := by
    rw [map_sub,map_mul,p_low,mul_left_comm,f,map_sub,map_mul,map_one,
      show reduce (N+1) X = tau (N+1) from rfl,inverts,mul_one,sub_self]
  rw [first_eq,map_sub,map_one,square_zero h (by rw [map_add,h,l,add_zero]),sub_zero]

theorem pair_low : (reduce (N+1)).mapMatrix (pair a) = 1 :=
  (pair_lift a).low (relative (Nat.succ_pos _) _).1

theorem pair_entry (i j : Fin 2) : reduce (N+1) (pair a i j) =
    (1:Matrix (Fin 2) (Fin 2) (RingAt (N+1))) i j := congrFun (congrFun (pair_low a) i) j

theorem pair_high (i : Fin 2) : reduce (N+1+(N+1)) (pair a i i) = 1 := by
  fin_cases i
  · exact first_high a
  have u : reduce (N+1) (pair a 0 1) = 0 := by rw [pair_entry];simp
  have v : reduce (N+1) (pair a 1 0) = 0 := by rw [pair_entry];simp
  have d := congrArg (reduce (N+1+(N+1))) (pair_lift a).det
  rw [det_fin_two,map_sub,square_zero u v,sub_zero,map_mul,first_high,one_mul,map_one] at d
  exact d

end WilliamsSSE.Paper.Factorial
end
