import Paper.SpectralFour

/-! # The fourth coordinate survives for the half-time automorphism -/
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

theorem four_detect {v : SG.Vector 4} (u : (v 1).val = 1) (h : 0 < 4) :
    Dilation.action h 2 v ∉ away 2 _ := by
  have w := Dilation.decompose v
  rw [Fin.sum_univ_four] at w
  change v = (v 0).val • generator 4 1 + (v 1).val • generator 4 2 +
    (v 2).val • generator 4 3 + (v 3).val • generator 4 4 at w
  have z : (v 0).val = 0 := by have e : (v 0).val < 1 := (v 0).isLt;omega
  have x : Dilation.action h 2 (generator 4 4) = 0 := by
    rw [Dilation.top h (by decide),show 2^4=4*4 by decide,mul_smul,Dilation.killed,smul_zero]
  have y : generator 4 3 ∈ away 2 _ := ⟨3,by decide,Dilation.killed 3 4⟩
  rw [z,u,zero_smul,one_smul,zero_add] at w
  intro a
  rw [w,map_add,map_add,map_nsmul,map_nsmul,x,smul_zero,add_zero,twice_two] at a
  have r := (away 2 _).sub_mem a ((away 2 _).nsmul_mem (away_map (Dilation.action h 2) y) (v 2).val)
  rw [add_sub_cancel_right] at r
  obtain ⟨t,k,e⟩ := detect_generator h r
  have d : 2 ∣ t := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) e
  exact Nat.prime_two.not_dvd_one (by simpa [k.gcd_eq_one] using Nat.dvd_gcd (dvd_refl 2) d)

open Stationary in
theorem four_sharp (t : 4 ≤ N) :
    ∃ (e : Stationary.D (scalar 4) ≃ₗ[ℤ] Stationary.D (scalar 4))
      (s : StationaryIso e), vector N s ∉ away 2 _ := by
  let a := Stationary.action halfTime
  refine ⟨_,equiv_stationary a,?_⟩
  have g : VectorOf N (equiv a).toLinearMap
      ((SG.rule N).cost (ints (scalar 2)) (ints (scalar 2))) :=
    ⟨ints (scalar 2),0,_,halfTime.models,four_step N,by rw [zero_smul,sub_zero]⟩
  rw [vector_unique (vector_spec N _) g]
  intro b
  have r := away_map (SG.project t) b
  rw [SG.natural_projection,step_value (by decide)] at r
  refine four_detect ?_ _ r
  rw [time_at]
  change ((Fintype.card (wheel 2 Binary.F).Base : Fin 2)).val = 1
  rw [Binary.alternating_count]
  decide

end WilliamsSSE.Paper.Spectral
end
