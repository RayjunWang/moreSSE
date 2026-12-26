import Paper.PhaseSourceRows
import Paper.OrbitPolynomial

/-!
# One delay for both directions and all nonnegative real combinations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner Module Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f z : E} {π : E →+* F} {h : ℕ}
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ}
variable [Algebra ℚ E] {s α β L j : ℕ} {o : Basis (Fin s) ℚ E}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
  {S : Type} [AddCommGroup S] {χ : E → S}

/-- The two source blocks are read separately. No bound on the number
of terms is needed, and the coefficients need not add to one. -/
def Uniform (Λ : Subring E) (o : Basis (Fin s) ℚ E)
    (A : Matrix J J ℕ) (D : Matrix K K ℕ) (ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ)
    (e f : E) (χ : E → S) (L j : ℕ) : Prop :=
  (∀ q : Fraction e f, Small Λ o L χ q → Both (combined A D) ψ j q) ∧
  ∀ (T : Type) [Fintype T] (v : T → Fraction e f),
    (∀ t, Small Λ o L χ (v t)) → ∀ c : T → ℝ, (∀ t, 0 ≤ c t) →
    PositiveRows A D j (∑ t, c t • realBoard (ψ (v t).forward)) ∧
    PositiveRows A D j (∑ t, c t • realBoard (ψ (v t).back))

theorem all_combinations (w : Observation Λ o (combined A D) ψ α β)
    (p : Sees (combined A D) ψ e f χ) (L : ℕ) :
    Uniform Λ o A D ψ e f χ L (delayAt (Fintype.card (J ⊕ K)) s α β L) := by
  refine ⟨fun q h => w.piece p q h,?_⟩
  intro T _ v h c k
  obtain ⟨m,n⟩ := w.real_combinations p h k
  exact ⟨read_rows m,read_rows n⟩

def delayBits (d s α β L : ℕ) := Orbit.polynomial d α (s+(L+β))

theorem delay_size (d s α β L : ℕ) :
    Forms.Fits (delayAt d s α β L) (delayBits d s α β L) :=
  Orbit.stop_bits _ _ _

end WilliamsSSE.Paper.PhaseColor
end
