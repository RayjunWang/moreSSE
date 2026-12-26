import Paper.StableApply

/-! # Bounds on the observed matrices from the original input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}
open WilliamsSSE.Lattice
open WilliamsSSE.Linear (Height)
variable {a : Gauge (Matrix J J ℚ)} {u d v r H : ℕ}
variable {t P : algebra A l} {Y : Matrix J J ℤ}
  {g : Gauge (algebra A l)} {o : Basis (Fin m) ℚ (algebra A l)}
  {x y : algebra A l} {X : Matrix J J ℤ} {b : ℕ}

variable {C : Matrix J J ℕ} {p : Projection t P n}

theorem Sized.observe (b : Sized p o u) (j : ints C=A) (g : Height A (2^u)) :
    Corner.Observation (adjoin (embed A l).range p) o C (watch (marks A l) P) u
      (readBits (Fintype.card J) m u) := by
  refine ⟨b.integral,b.entries,?_,?_,p.product _⟩
  · subst A
    intro i j
    have t := g i j
    rw [ints_apply,abs_of_nonneg (Nat.cast_nonneg _)] at t
    exact_mod_cast t
  · intro x
    rw [Corner.timeOf,j]
    exact (P*x).property.1

theorem visible (P x : algebra A l) :
    PhaseColor.Supported l (watch (marks A l) P x) := (P*x).property.2

omit [DecidableEq J] [Fintype J] in
theorem scaled_input (b : ∀ i j, C i j ≤ 2^u) : Height (ints C) (2^u) := by
  intro i j
  rw [ints_apply,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast b i j

end WilliamsSSE.Paper.StableOrder
end
