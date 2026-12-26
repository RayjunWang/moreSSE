import Paper.NormalJointData

/-!
# Synchronizing the analytic estimates and protected orbits at every stage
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

variable {c : ℕ} {F : Matrix (Fin m) (Fin n) ℕ} {G : Matrix (Fin n) (Fin m) ℕ}

theorem at_stages (w : Lag A B F G c) (tail : SG.Tail A N) (le : N ≤ l)
    (e : Action.Word A t.graph P) (e' : Action.Word B q.graph Q)
    (a₀ : Ample l t) (a₁ : Ample l q) (v : Matched t q h ν R₀ u b j) :
    ∃ ρ, ∀ᶠ T in atTop, ∃ (p : Parameters t q m N l j h ν R₀ ρ)
      (S U : Scalar) (X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U) (Y : Equipped X p.c),
      Together T A B p Y := by
  obtain ⟨ρ,r⟩ := paired_analytic e e' a₀ a₁ v (equal_cycles w e e') N
  refine ⟨ρ,?_⟩
  filter_upwards [r] with T hT
  obtain ⟨p,S,U,X,Y,a,d,f⟩ := hT
  have lt : N < 2^p.T := by rw [p.twice]; exact lt_of_lt_of_le p.above (Nat.le_add_right ..)
  have same := central_eq v.equal p.n
  refine ⟨p,S,U,X,Y,a,d,f,lt,same,?_,supply e a₀ tail Y,?_⟩
  · intro x _ s
    exact ⟨Streams.equal_count w x, short Y e a₀ x (s.trans le) (s.trans_lt lt)⟩
  · intro M _ _ g g' x y
    exact d.phases e e' x y same

end WilliamsSSE.Paper.Normalization
end
