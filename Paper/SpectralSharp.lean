import Paper.SpectralDetect

/-! # Sharp uniform threshold for the characteristic polynomial criterion -/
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

theorem spectral_sharp (pp : Nat.Prime p) (t : p ≤ N) :
    ∃ (B : Mat 1 1), (∀ i : ℕ, 0 < i → (p:ℤ)^(weight p N*i) ∣
      (1-(X:Z) • cm (ints B)).det.coeff i) ∧
      ∃ (e : Stationary.D B ≃ₗ[ℤ] Stationary.D B)
        (s : Stationary.StationaryIso e), Stationary.vector N s ∉ away p _ := by
  refine ⟨scalar (p^weight p N),weaker _ _,?_⟩
  let P (r : ℕ) := ∃ (e : Stationary.D (scalar r) ≃ₗ[ℤ] Stationary.D (scalar r))
    (s : Stationary.StationaryIso e), Stationary.vector N s ∉ away p _
  change P (p^Dilation.weight p N)
  by_cases h : p = 2 ∧ 4 ≤ N
  · rw [Dilation.weight, if_pos h]
    obtain ⟨rfl,u⟩ := h
    exact four_sharp u
  rw [Dilation.weight,if_neg h,pow_one]
  exact first_sharp pp t

end WilliamsSSE.Paper.Spectral
end
