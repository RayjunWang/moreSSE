import Paper.CoefficientLeast

/-! # Orders of the reduced Dennis–Stein generators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Layers Residues Polynomial
open scoped Fin.CommRing Fin.NatCast
variable {N q : ℕ} {h : 0 < N} {f g : Polynomial ℤ}

theorem reduced_here (h : 0 < N) (a : 0 < q) (i : Fin N) :
    (coordinateIso h a (hbar h q i)) i = 1 := by
  rw [hbar,arrow_formula]
  change ZMod.castHom (Nat.gcd_dvd_right (dropPrimes q) (i.val+1))
      (ZMod ((dropPrimes q).gcd (i.val+1))) (axis N i i) = 1
  rw [axis_here]
  exact map_one _

theorem reduced_off (h : 0 < N) (a : 0 < q) {i j : Fin N} (u : j ≠ i) :
    (coordinateIso h a (hbar h q i)) j = 0 := by
  rw [hbar,arrow_formula]
  change ZMod.castHom (Nat.gcd_dvd_right (dropPrimes q) (j.val+1))
      (ZMod ((dropPrimes q).gcd (j.val+1))) (axis N i j) = 0
  rw [axis,Pi.single_eq_of_ne u]
  exact map_zero _

theorem hbar_killed (h : 0 < N) (a : 0 < q) (i : Fin N) (r : ℕ) :
    r • hbar h q i = 0 ↔ (dropPrimes q).gcd (i.val+1) ∣ r := by
  rw [← (coordinateIso h a).injective.eq_iff,map_nsmul,map_zero]
  constructor
  · intro e
    have t := congrFun e i
    rw [Pi.smul_apply,reduced_here,Nat.smul_one_eq_cast] at t
    exact (ZMod.natCast_eq_zero_iff ..).mp t
  · intro e
    funext j
    rw [Pi.smul_apply]
    by_cases b : j = i
    · subst j
      rw [reduced_here,Nat.smul_one_eq_cast]
      exact (ZMod.natCast_eq_zero_iff ..).mpr e
    rw [reduced_off h a b,smul_zero]
    rfl

theorem hbar_order (h : 0 < N) (a : 0 < q) (i : Fin N) :
    addOrderOf (hbar h q i) = (dropPrimes q).gcd (i.val+1) := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero,hbar_killed h a]
  · rw [← hbar_killed h a,← addOrderOf_dvd_iff_nsmul_eq_zero]

end WilliamsSSE.Paper.Coefficients
end
