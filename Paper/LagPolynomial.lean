import Paper.CostLag

/-! # The exponential nonnegative lag bound for explicitly encoded matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortLag
open Matrix Williams Williams.Components
variable {A B : Square} {b n k : ℕ}

theorem Both.mono {d : ℕ} (q : Both A B b) (e : b ≤ d) : Both A B d := by
  have t : (2:ℕ)^b ≤ 2^d := Nat.pow_le_pow_right (by decide) e
  constructor
  · intro h
    obtain ⟨k,z,g,m⟩ := q.1 h
    exact ⟨k,z,g.trans t,m⟩
  · intro h
    obtain ⟨k,X,Y,z,g,m,l⟩ := q.2 h
    exact ⟨k,X,Y,z,g.trans t,m,l⟩

/-- The same polynomial works for both kinds of witness, including zero-size inputs.
The length of a realizing word and its delay are not bounded here. -/
theorem short_lag :
    ∃ P : Polynomial ℕ, ∀ (A B : Square) (n : ℕ), size A+size B ≤ n →
      (ShiftEquivalent A B → ∃ d, 0<d ∧ d ≤ 2^P.eval n ∧ AtLag A B d) ∧
      (SSE A B → ∃ d X Y, 0<d ∧ d ≤ 2^P.eval n ∧ Lag A.2 B.2 X Y d ∧
        ∃ a, Action.Word A.2 B.2 (X*B.2^a)) := by
  obtain ⟨P,h⟩ := polynomial_cost Costed.index
  exact ⟨P,fun _ _ n a => (explicit a).mono (h n)⟩

end WilliamsSSE.Paper.ShortLag
end
