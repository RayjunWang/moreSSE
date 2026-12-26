import Paper.NormalUniform

/-!
# Paired normalization with one choice of all parameters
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

/-- The phase instructions, analytic conclusions and positive presentation
refer to the same two boards at the same dyadic cutoff. -/
structure Together (T : ℕ) (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (p : Parameters t q m N l j h ν R₀ ρ)
    {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} (Y : Equipped X p.c) : Prop where
  choices : Chosen T p
  paired : Paired A B p Y
  estimates : Estimates T p Y
  cutoff : N < 2^p.T
  same : central t p.n = central q p.n
  shortCycles : ∀ d, ∀ [NeZero d], d ≤ N →
    Periods.count d A = Periods.count d B ∧
    Periods.count d A = d * (loopsAt X.x.D d).card ∧
    ∀ i ∈ loopsAt X.x.D d,
      markedList (2^p.T) X.x.D Y.i (original i) = Polynomial.X^d
  laterCycles : ∀ d, N < d → d ≤ 2^p.T →
    ∃ i, markedList (2^p.T) X.x.D Y.i i = Polynomial.X^d
  phases : ∀ {M : Type} [AddCommGroup M] [Module Bridge.Z M]
    {g : Fin m → M} {g' : Fin n → M},
    Model (turn (ints A)) g → Model (turn (ints B)) g' →
    Changes p.s p.r p.R p.f (2^p.T) (center (central t p.n)) p.w
      (markedList (2^p.T) X.x.D Y.i) A g Y.x.board (basic (2^p.T) Y.x.D) ∧
    Changes p.s p.r p.R p.f (2^p.T) (center (central t p.n)) p.w
      (markedList (2^p.T) X.x.D Y.i) B g' Y.y.board (basic (2^p.T) Y.x.D)

end WilliamsSSE.Paper.Normalization
end
