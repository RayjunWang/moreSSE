import Paper.OrbitSynthesis

/-! # Equivalence with the original integer matrix problem, allowing time zero -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron Williams.PositiveDelay
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)

theorem nonnegative_shift (v : 0 ≤ iterateColumn A y t) (u : t ≤ n) :
    0 ≤ iterateColumn A y n := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  have w := positive_map (A^s) v
  rw [mulVec_zero,← realM_pow,iterateColumn,mulVec_mulVec,← pow_add,add_comm s t] at w
  exact w

theorem shift_iff (A : Matrix I I ℕ) (y : I → ℤ) (t : ℕ) :
    0 ≤ ints A ^ t *ᵥ y ↔ 0 ≤ iterateColumn A y t := by
  rw [← ints_pow]
  change 0 ≤ shifted A y t ↔ _
  constructor
  · intro q i
    change 0 ≤ iterateColumn A y t i
    rw [← shifted_real]
    exact_mod_cast (show 0 ≤ shifted A y t i from q i)
  intro q i
  have z : 0 ≤ iterateColumn A y t i := q i
  rw [← shifted_real] at z
  exact_mod_cast z

theorem Input.criterion (h : Input A y a b) :
    Screen A y ↔ ∃ t, 0 ≤ ints A ^ t *ᵥ y := by
  constructor
  · intro v
    exact ⟨_,(shift_iff _ _ _).mpr (h.full v _ le_rfl)⟩
  rintro ⟨t,f⟩
  exact h.screen ⟨t,fun _ e => nonnegative_shift ((shift_iff _ _ _).mp f) e⟩

theorem Input.deadline (h : Input A y a b) (e : ∃ t, 0 ≤ ints A ^ t *ᵥ y) :
    0 ≤ ints A ^ stop (Fintype.card I) a b *ᵥ y :=
  (shift_iff _ _ _).mpr (h.full (h.criterion.mpr e) _ le_rfl)

end WilliamsSSE.Paper.Orbit
end
