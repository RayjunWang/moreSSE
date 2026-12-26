import Paper.ClearingPeriod

/-! # Independent clearing by all sufficiently large powers of the original period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

def EventuallyPositive (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    (q : ℕ) (X : Matrix I J ℚ) (W : Matrix J I ℚ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j ≥ N, Nonnegative A B q X W i j

theorem transport (f : Iso A B r s q π ρ X W) (hq : 0 < q) (hm : 0 < m)
    (g : EventuallyPositive A B q X W) : EventuallyPositive A B m X W := by
  obtain ⟨N,h⟩ := g
  have a := h (m*N) (Nat.le_mul_of_pos_left N hm) (m*N) (Nat.le_mul_of_pos_left N hm)
  have t : m*(q*N) = q*(m*N) := by ring
  exact ⟨q*N,fun _ i _ j => (a.switch t t).later (f.reperiod hq hm) i j⟩

variable [Fintype P] [DecidableEq P]

/-- L is the period in the stationary group, q is a sufficiently long
common time at which all diagonal rectangles are full. -/
theorem signed_criterion {L : ℕ} (hl : 0 < L) (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s L π ρ X W) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (h : Cut I J q a b) :
    PhaseSigns r s (ints A^q) (ints B^q) Z ↔ EventuallyPositive A B L X W := by
  have g := f.reperiod hl u.order
  rw [criterion u v g l t h]
  exact ⟨transport g u.order hl,transport f hl u.order⟩

theorem test {L : ℕ} (hl : 0 < L) (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s L π ρ X W) :
    ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∃ Z Y,
      Reads B q a X Z ∧ Reads A q b W Y ∧ Linear.Pair A B r s q Z Y (a+b) ∧
      (PhaseSigns r s (ints A^q) (ints B^q) Z ↔ EventuallyPositive A B L X W) := by
  obtain ⟨N,t⟩ := (f.reperiod hl u.order).clears u v
  refine ⟨N,?_⟩
  intro a ha b hb
  obtain ⟨Z,Y,l,y,h,d⟩ := t a ha b hb
  exact ⟨Z,Y,l,y,d,signed_criterion hl u v f l y h⟩

end WilliamsSSE.Paper.Clearing
end
