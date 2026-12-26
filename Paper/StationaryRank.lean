import Paper.StationaryLinear

/-!
# Rank and the inverse of polynomial time
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Bridge
variable {m n k a : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n}

theorem rank_le (A : Mat m m) : Module.rank ℤ (D A) ≤ m := by
  rw [LinearEquiv.rank_eq (presentationEquiv A)]
  simpa only [Fintype.card_fin] using (columnModel A).rank

theorem inverse_time (A : Mat m m) (i : ℕ) (x : Column m) :
    time A (atLevel A i (ints A *ᵥ x)) = atLevel A i x := by
  rw [time_at]
  simpa only [pow_one] using raise_by (A := A) i 1 x

theorem shift_unit (A : Mat m m) :
    Function.Bijective (fun z : Presentation A => (X : ℤ[X]) • z) := by
  refine ⟨(columnModel A).injective,?_⟩
  intro z
  obtain ⟨y,rfl⟩ := (presentationEquiv A).surjective z
  obtain ⟨i,x,rfl⟩ := represent y
  exact ⟨presentationEquiv A (atLevel A i (ints A *ᵥ x)),by
    change (X : ℤ[X]) • presentationEquiv A _ = _
    rw [← presentation_time,inverse_time]⟩

end WilliamsSSE.Paper.Stationary
end
