import Paper.CoefficientEnlarged

/-! # Exact kernel of reduction modulo the integer q -/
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

theorem improve (h : 0 < N) (a : 0 < q) (k : ℕ)
    (u : ∀ v : SG.Vector N, (radical q)^k • (dropPrimes q • v) ∈ vanish h q) :
    ∀ v : SG.Vector N, dropPrimes q • v ∈ vanish h q := by
  induction k with
  | zero => simpa using u
  | succ k ih =>
    apply ih
    intro v
    have f := mul_member N (dropPrimes q) v
    rw [← enlarged_eq h a,enlarged,AddSubgroup.mem_sup] at f
    obtain ⟨x,hx,_,⟨y,rfl⟩,e⟩ := f
    rw [← e,smul_add]
    refine (vanish h q).add_mem ((vanish h q).nsmul_mem hx _) ?_
    have w := u y
    rw [pow_succ,mul_smul,← mul_smul (radical q) (dropPrimes q),reconstruct] at w
    exact w

theorem kernel (h : 0 < N) (a : 0 < q) : vanish h q = multiples N (dropPrimes q) := by
  refine le_antisymm (inclusion h a) ?_
  rintro v ⟨w,rfl⟩
  apply improve h a (q*N) _ w
  intro y
  have d : q^N ∣ radical q ^ (q*N) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (finite_radical a) _
  obtain ⟨k,e⟩ := d
  rw [e,mul_comm,mul_smul]
  exact (vanish h q).nsmul_mem (exponent h q _) _

theorem criterion (h : 0 < N) (a : 0 < q) (v : SG.Vector N) :
    push (modOut N q) (tag h v)=1 ↔
      ∀ i, (dropPrimes q).gcd (i.val+1) ∣ (v i).val := by
  change v ∈ vanish h q ↔ _
  rw [kernel h a,test_multiple]

end WilliamsSSE.Paper.Coefficients
end
