import Paper.NormalBanach

/-! # Paired normalization with logarithmic losses and analytic error on the closed disk -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h r R u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}

open Williams.PositiveDelay
variable {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

def SheetEstimates {K : Type} [Fintype K] [DecidableEq K] (T : ℕ) (d : ℝ)
    (hr : 0 < r) (f : ℝ) (k : ℕ) (Z : Scalar) (x : Sheet K) :=
  TailEstimates T d hr k (highPart k x Z) (leading f r x.board.entrance)
    (leading f r x.board.exit)

structure Estimates (T : ℕ) (p : Parameters t q m N l j h ν R₀ ρ)
    {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} (Y : Equipped X p.c) : Prop where
  many : T < Fintype.card (Stations X.L)
  few : (Fintype.card (Stations X.L) : ℝ) ≤ uniformLoss T
  inverse : InverseBound T p.rad.positive (basic (2^p.T) Y.x.D)
  source : SheetEstimates T (factorBase T ν h) p.rad.positive p.f (2^p.T) (central t p.n) Y.x
  target : SheetEstimates T (factorBase T ν h) p.rad.positive p.f (2^p.T) (central t p.n) Y.y

/-- The individual estimates use the same loss, for every sufficiently
large T, and for all row and column indices. -/
theorem paired_analytic (e : Action.Word A t.graph P) (e' : Action.Word B q.graph Q)
    (a₀ : Ample l t) (a₁ : Ample l q) (v : Matched t q h ν R₀ u b j)
    (z : cycles (pulse 1 t.graph) = cycles (pulse 1 q.graph)) (N : ℕ) :
    ∃ ρ, ∀ᶠ T in atTop, ∃ (p : Parameters t q m N l j h ν R₀ ρ)
      (S U : Scalar) (X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U) (Y : Equipped X p.c),
      Chosen T p ∧ Paired A B p Y ∧ Estimates T p Y := by
  obtain ⟨ρ,o⟩ := paired e e' a₀ a₁ v z N
  refine ⟨ρ,?_⟩
  filter_upwards [o] with T w
  obtain ⟨p,S,U,X,Y,c,d⟩ := w
  obtain ⟨a,g⟩ := dimensions c d
  have hs := v.source.start
  have vs := zero_lt_one.trans v.source.growth
  exact ⟨p,S,U,X,Y,c,d,a,g.trans c.budget_le,c.internal hs vs d.diagonal,
    c.tail hs vs d.first.tail,c.tail hs vs d.second.tail⟩

end WilliamsSSE.Paper.Normalization
end
