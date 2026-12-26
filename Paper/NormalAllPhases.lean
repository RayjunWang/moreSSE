import Paper.NormalPrescribe

/-!
# The same sites support arbitrary instructions on both normalized boards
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

open Phase
variable {p : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} {Y : Equipped X p.c}

def AllPhases {K : Type} (w : K → Bridge.Z)
    (f : Requested A N k ↪ K) : Prop :=
  ∀ (v : ∀ j : Requested A N k, Fin (duration j)) (σ : Equiv.Perm (Requested A N k)),
    (∀ j, duration (σ j) = duration j) →
    ∃ δ : K → ℕ, ∃ τ : Equiv.Perm K, Admissible w δ ∧ w ∘ τ = w ∧
      (∀ j, δ (f j) = (v j).val ∧ τ (f j) = f (σ j)) ∧
      ∀ i ∉ Set.range f, δ i = 0 ∧ τ i = i

theorem Together.instructions (d : Together T A B p Y) :
    ∃ f : Requested A N (2^p.T) ↪ Stations X.L,
      (∀ a, markedList (2^p.T) X.x.D Y.i (f a) = Polynomial.X^(duration a)) ∧
      AllPhases (markedList (2^p.T) X.x.D Y.i) f := by
  obtain ⟨f,a⟩ := d.sites
  exact ⟨f,a,extend_phases f _ duration a⟩

end WilliamsSSE.Paper.Normalization
end
