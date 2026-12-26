import Paper.CoefficientLeading

/-! # A power of the modulus annihilates the reduced group -/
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
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

theorem exponent_step (h : 0 < N) (q : ℕ) (i : Fin N) (v : SG.Vector N)
    (a : Starts i.val v) :
    ∃ w ∈ vanish h q, Starts (i.val+1) (q • v-w) := by
  let c := digit h (relator N q i.val) (tau N)
  have u : c ∈ vanish h q := zero_price h (dvd_mul_right _ _)
  refine ⟨(v i).val • c,(vanish h q).nsmul_mem u _,move i _ _ (a.smul q)
    ((rel_starts h q _).smul _) ?_⟩
  unfold c
  rw [Pi.smul_apply,Pi.smul_apply,rel_price,nsmul_eq_mul,nsmul_eq_mul,
    Fin.cast_val_eq_self,mul_comm]

theorem exponent_at (h : 0 < N) (q : ℕ) (k : ℕ) (e : k ≤ N)
    (v : SG.Vector N) (u : Starts k v) : q^(N-k) • v ∈ vanish h q := by
  by_cases z : k=N
  · subst k
    rw [u.full,smul_zero]
    exact (vanish h q).zero_mem
  obtain ⟨w,g,f⟩ := exponent_step h q ⟨k,by omega⟩ v u
  have a := exponent_at h q (k+1) (by omega) _ f
  have r := (vanish h q).add_mem a ((vanish h q).nsmul_mem g (q^(N-(k+1))))
  rwa [smul_sub,sub_add_cancel,← mul_smul,← pow_succ,show N-(k+1)+1=N-k by omega] at r
termination_by N-k
decreasing_by omega

theorem exponent (h : 0 < N) (q : ℕ) (v : SG.Vector N) : q^N • v ∈ vanish h q :=
  exponent_at h q 0 (by omega) v (fun _ e => by omega)

def enlarged (h : 0 < N) (q : ℕ) := vanish h q ⊔ multiples N q

theorem weaker (h : 0 < N) (a : 0 < q) :
    enlarged h q ≤ multiples N (dropPrimes q) := by
  refine sup_le (inclusion h a) ?_
  rintro v ⟨x,rfl⟩
  refine ⟨radical q • x,?_⟩
  rw [← mul_smul,mul_comm,reconstruct]

end WilliamsSSE.Paper.Coefficients
end
