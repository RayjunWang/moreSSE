import Paper.SpectralScalar

/-! # A nontrivial prime component at every higher level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
open Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat)
open Decoration
open scoped Fin.CommRing Fin.NatCast
variable {p n m N i : ℕ}

open Stationary

theorem time_at (A : Mat n n) (i : Fin N) :
    timeValue A N i = (Fintype.card (wheel (i.val+1) A).Base : Fin (i.val+1)) := by
  have r := clock_price A 1 N
  rw [one_smul,Nat.cast_one,← inspect_price,clock_value] at r
  rw [← r,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [SG.rotation, SG.transfer, W]
  · intro j _ w
    exact dif_neg (fun h => w (Fin.ext (Nat.succ.inj h)))
  simp

theorem prime_time (pp : Nat.Prime (p+1)) (t : p+1 ≤ N) :
    timeValue (scalar (p+1)) N ∉ away (p+1) _ := by
  rintro ⟨k,h,b⟩
  have r := congrFun b ⟨p,t⟩
  rw [Pi.smul_apply,time_at,Pi.zero_apply] at r
  let count := Fintype.card (wheel (p+1) (scalar (p+1))).Base
  have v : p+1 ∣ k*count := by
    rw [← Fin.natCast_eq_zero,Nat.cast_mul,← nsmul_eq_mul]
    exact r
  have u : p+1 ∣ 1+count := (prime_count pp).symm ▸
    dvd_pow_self _ (show p ≠ 0 by have := pp.one_lt;omega)
  exact pp.not_dvd_one ((Nat.dvd_add_iff_left (h.dvd_of_dvd_mul_left v)).mpr u)

theorem first_sharp (pp : Nat.Prime p) (t : p ≤ N) :
    ∃ (e : Stationary.D (scalar p) ≃ₗ[ℤ] Stationary.D (scalar p))
      (s : StationaryIso e), vector N s ∉ away p _ := by
  obtain _|p := p
  · exact (pp.ne_zero rfl).elim
  let a := Stationary.action (tickRep (scalar (p+1)))
  refine ⟨_,equiv_stationary a,?_⟩
  have r := (Raw.tick (scalar (p+1))).delayed.vector N (tickRep _).models
  rw [vector_unique (vector_spec N (equiv_stationary a)) r,inspect_price]
  have h := clock_price (scalar (p+1)) 1 N
  rw [Nat.cast_one,one_smul] at h
  rw [h]
  exact prime_time pp t

end WilliamsSSE.Paper.Spectral
end
