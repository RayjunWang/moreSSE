import Paper.NormalAllPhases

/-!
# Realizing arbitrary instructions on the selected orbit sites
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

open Phase Detection Williams.Restriction.Truncation

variable {K : Type} [Fintype K] [DecidableEq K]
  {M : Type} [AddCommGroup M] [Module Bridge.Z M]
  {s : Scale} {r R f : ℝ} {z : Bridge.Z} {w : Rounding.S}
  {L : K → Bridge.Z} {c : Fin n → M} {q₁ : Board K} {V : K → Rounding.S}
  {e : Requested A N k ↪ K}

/-- Phase shifts and length-preserving permutations of the required
orbits can be chosen freely after the initial endpoint is fixed. -/
def FreeAt (s : Scale) (r R f : ℝ) (k : ℕ) (z : Bridge.Z) (w : Rounding.S)
    (L : K → Bridge.Z) (B : Matrix (Fin n) (Fin n) ℕ) (c : Fin n → M)
    (q₁ : Board K) (V : K → Rounding.S) (e : Requested A N k ↪ K) : Prop :=
  ∃ o : Endpoint s r R f k z w L B c, o.q = q₁ ∧
    ∀ (v : ∀ j : Requested A N k, Fin (duration j))
      (σ : Equiv.Perm (Requested A N k)), (∀ j, duration (σ j) = duration j) →
      ∃ (δ : K → ℕ) (τ : Equiv.Perm K) (o' : Endpoint s r R f k z w L B c)
        (u : Linked k (refMat L z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
        (∀ j, δ (e j) = (v j).val ∧ τ (e j) = e (σ j)) ∧
        (∀ i ∉ Set.range e, δ i = 0 ∧ τ i = i) ∧
        Performs L z u.first δ τ ∧ After s r R f k B o'.q z w V

theorem Changes.freely (x : Changes s r R f k z w L B c q₁ V)
    (a : AllPhases L e) : FreeAt s r R f k z w L B c q₁ V e := by
  obtain ⟨o,r,g⟩ := x
  refine ⟨o,r,?_⟩
  intro v σ h
  obtain ⟨δ,τ,m,b,hit,miss⟩ := a v σ h
  obtain ⟨o',t,act,z⟩ := g δ τ m b
  exact ⟨δ,τ,o',t,hit,miss,act,z⟩

end WilliamsSSE.Paper.Normalization
end
