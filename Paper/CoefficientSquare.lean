import Paper.CoefficientCut

/-! # Each positive coefficient is a torsion-free square-zero layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}

theorem eta_detect (g : 0 < i) (v : i < N) (a : 0 < q) (m : ℤ)
    (e : (m:Cut N q (i+1))*eta N q i=0) : m=0 := by
  rw [eta,← map_intCast (out N q (i+1)),← map_mul,out_ker] at e
  obtain ⟨x,e⟩ := e
  have t := congrArg (downgrade (show i+1 ≤ N from v)) e
  simp only [relator,map_mul,map_pow,downgrade_tau,tau_nil,zero_mul,mul_zero,
    map_natCast,map_intCast] at t
  have h := (truncation_data i g).detect (m*(q:ℤ)) (by
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc];exact t)
  exact (mul_eq_zero.mp h).resolve_right (by omega)

theorem square (g : 0 < i) (v : i < N) (a : 0 < q) :
    Data (varT N q i) (eta N q i) where
  kill := cut_kill N q i
  first := cut_first
  detect := eta_detect g v a
  small := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
    have e : eta N q (j+1) = varT N q (j+1) * out N q (j+2) (relator N q j) := by
      rw [eta,rel_succ,map_mul,varT,mul_comm]
    conv => lhs;rhs;rw [e]
    rw [← mul_assoc,cut_kill,zero_mul]

theorem full_out {z : St (RingAt N)} (e : push (out N q N) z=1) : z=1 := by
  apply (show z ∈ (⊥:Subgroup (St (RingAt N))) → z=1 from fun a => a)
  apply in_kernel (out_onto _ _ _) _ _ e
  intro i j ij x hx
  rw [out_ker,relator,tau_nil,mul_zero,zero_dvd_iff] at hx
  rw [hx,rzero ij]
  exact Subgroup.one_mem _

theorem initial_out {z : St (RingAt N)} (e : push (modOut N q) z=1) :
    push (out N q 0) z=1 := by
  change z ∈ (push (out N q 0)).ker
  apply in_kernel (onto_mod _ _) _ _ e
  intro i j ij x hx
  have g : out N q 0 x=0 := by rw [out_ker,relator,pow_zero,mul_one];exact (mod_ker _).mp hx
  rw [MonoidHom.mem_ker,push_root,g,rzero ij]

end WilliamsSSE.Paper.Coefficients
end
