import Paper.NormalPair

/-! # Paired normalization for all sufficiently large dyadic cutoffs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open scoped Topology
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {s : Scale} {ν ρ R₀ h r R u a b L μ f : ℝ} {w z : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {t : Pin I} {q : Pin J}

variable {l₀ l₁ : ℕ}


open Williams.PositiveDelay
variable {A : Matrix (Fin m) (Fin m) ℕ} {B₁ : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}


theorem paired (e : Action.Word A t.graph P) (e' : Action.Word B₁ q.graph Q)
    (a₀ : Ample l t) (a₁ : Ample l q) (v : Matched t q h ν R₀ u b j)
    (z : cycles (pulse 1 t.graph) = cycles (pulse 1 q.graph)) (N : ℕ) :
    ∃ ρ, ∀ᶠ T in atTop, ∃ (p : Parameters t q m N l j h ν R₀ ρ)
      (S U : Scalar) (X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U) (Y : Equipped X p.c),
      Chosen T p ∧ Paired A B₁ p Y := by
  obtain ⟨ρ,d,t₀⟩ := counts v.source a₀.1 a₀.2.1
  obtain ⟨σ,c,t₁⟩ := counts v.target a₁.1 a₁.2.1
  have co := enlarge t₀ (le_max_left ρ σ)
  have co' := enlarge t₁ (le_max_right ρ σ)
  refine ⟨max ρ σ,?_⟩
  filter_upwards [choice v a₀ co co' m N] with T a
  obtain ⟨p,r⟩ := a
  have w := central_eq v.equal p.n
  obtain ⟨S,U,b,X,⟨Y⟩⟩ := p.sheets a₀ a₁ w z
  exact ⟨p,S,U,X,Y,r,pair p e e' co co' w Y b⟩

variable {p₀ : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p₀.n l p₀.T p₀.B (2*p₀.p) (2*p₀.p) S U} {Y : Equipped X p₀.c}

theorem dimensions (a : Chosen T p₀) (y : Paired A B₁ p₀ Y) :
    T < Fintype.card (Stations X.L) ∧ (Fintype.card (Stations X.L):ℝ) ≤ budget T := by
  have v := a.stage
  subst T
  exact ⟨(grows _).1.trans_le y.many, y.few.trans a.loss.le⟩

/-- Express every scale bound in powers of the fixed subexponential budget
and the root of the epsilon in Proposition 6.1. -/
theorem translate (a : Chosen T p₀) (hp : 0 < h) (vp : 0 < ν) (d : ℕ) (i : ℤ) :
    budget T ^ i * ((ν*h)^(Timing.length T+1))^d ≤ p₀.s.val d i ∧
    p₀.s.val d i ≤ budget T ^ (i+(d:ℤ)) * ((ν*h)^(Timing.length T+1))^d := by
  rw [← a.loss,← a.height,Scale.val,Scale.power,zpow_add₀ p₀.s.positive.ne',zpow_natCast,
    mul_assoc,← mul_pow]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a.lower _) (p₀.s.pow_pos i).le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p₀.s.small.le a.upper _) (p₀.s.pow_pos i).le

end WilliamsSSE.Paper.Normalization
end
