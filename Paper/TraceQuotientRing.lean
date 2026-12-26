import Paper.TraceIdeal
import Mathlib.RingTheory.Artinian.Ring

/-!
# Equivalence of the two semisimplicity criteria
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

theorem semisimple : IsSemisimpleRing D ↔ Order.Perfect D := by
  let _ : IsArtinianRing D := IsArtinianRing.of_finite ℚ D
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  constructor
  · intro h x hx
    have g := (criterion isTrace x).mpr hx
    rwa [h,Ideal.mem_bot] at g
  intro h
  exact eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h _ ((criterion isTrace x).mp hx))

theorem quotient_semisimple (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    IsSemisimpleRing (D ⧸ Ring.jacobson D) := by
  let _ : IsArtinianRing D := IsArtinianRing.of_finite ℚ D
  exact IsSemiprimaryRing.isSemisimpleRing

variable {E : Type} [Ring E] [Algebra ℚ E] [FiniteDimensional ℚ E]
variable {π : D →ₐ[ℚ] E} {s : D} {τ : D →ₗ[ℚ] ℚ}

omit [FiniteDimensional ℚ E] in
theorem weighted (h : Order.Reduction π s τ) (x : D) :
    π x = 0 ↔ s*x ∈ Ring.jacobson D :=
  (h.zero x).trans (criterion h.trace _).symm

omit [FiniteDimensional ℚ E] in
theorem localized (h : Order.Reduction π s τ) (hs : IsUnit s) (x : D) :
    π x = 0 ↔ x ∈ Ring.jacobson D := by
  rw [weighted h]
  constructor
  · intro e
    obtain ⟨u,rfl⟩ := hs
    simpa using (Ring.jacobson D).mul_mem_left (↑u⁻¹) e
  exact (Ring.jacobson D).mul_mem_left _

theorem reduction_semisimple (h : Order.Reduction π s τ) : IsSemisimpleRing E :=
  semisimple.mpr fun _ z => h.perfect z

end WilliamsSSE.Paper.RegularTrace
end
