import Paper.PhasePeriod

/-! # Computable comparison using only short powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.Components
variable {I : Type} [Fintype I] [DecidableEq I]
  {A : Matrix I I ℕ} {x y : I} {n m d L p q g : ℕ}

theorem period_le (r : Recurrent A) (x : I) : period A x ≤ Fintype.card I := by
  obtain ⟨l,t,u,e⟩ := small_return r x
  exact (Nat.le_of_dvd t ((period_spec r x).2.2 l e)).trans u

theorem common (r : Recurrent A) (x : I) : period A x ∣ (Fintype.card I).factorial :=
  Nat.dvd_factorial (period_spec r x).1 (period_le r x)

theorem bound (r : Recurrent A) (x y : I) :
    Nat.gcd (period A x) (period A y) * Fintype.card I ≤ Fintype.card I ^ 2 := by
  rw [sq]
  exact Nat.mul_le_mul_right _ ((Nat.gcd_le_left _ (period_spec r x).1).trans (period_le r x))

theorem short_test (r : Recurrent A) (h : 0<L) (b : period A x ∣ L) (y : I) (d : ℕ) :
    Route A x y L d ↔ SmallTest A x y (Nat.gcd (period A x) (period A y)) d :=
  route_iff (period_spec r x).2.1 (period_spec r y).2.1 (period_spec r x).1 b h d

end WilliamsSSE.Paper.PhaseOrder
end
