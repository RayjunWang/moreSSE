import Paper.ClearingPhase

/-! # Independent positive delays including all later times -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] [DecidableEq P] {r : I → P} {s : J → P}

variable [Fintype P]

theorem all_delays (u : Linear.Frame A r q) (v : Linear.Frame B s q)
    (g : Linear.Pair A B r s q Z Y k) (hq : 0 < q) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔
      ∃ N, ∀ a ≥ N, ∀ b ≥ N, Realized A B Z Y (q*k) a b := by
  constructor
  · intro e
    have h := (phase u v g).mp e
    obtain ⟨N,hN⟩ := (one_step_signs hq (Nat.add_zero (q*k)) g.lag (good_ints A)
      (good_ints B) u.onto v.onto u.fills v.fills g.along
      (by simpa only [pow_zero,Matrix.one_mul] using g.across)).mp h
    exact ⟨N,fun a ha b hb => realize g.lag (hN a ha).1 (hN b hb).2.1⟩
  · rintro ⟨N,h⟩
    exact positive_of_realized u v g hq (h N le_rfl N le_rfl)

theorem all_multiples (u : Linear.Frame A r q) (v : Linear.Frame B s q)
    (g : Linear.Pair A B r s q Z Y k) (hq : 0 < q) (hd : 0 < d) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔
      ∃ N, ∀ a ≥ N, ∀ b ≥ N, Realized A B Z Y (q*k) (d*a) (d*b) := by
  constructor
  · intro e
    obtain ⟨N,h⟩ := (all_delays u v g hq).mp e
    exact ⟨N,fun a ha b hb => h _ (ha.trans (Nat.le_mul_of_pos_left a hd))
      _ (hb.trans (Nat.le_mul_of_pos_left b hd))⟩
  · rintro ⟨N,h⟩
    exact positive_of_realized u v g hq (h N le_rfl N le_rfl)

end WilliamsSSE.Paper.Clearing
end
