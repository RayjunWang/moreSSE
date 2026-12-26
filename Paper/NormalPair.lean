import Paper.NormalSide

/-! # Both normalized presentations at one cutoff -/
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


/-- The two boards, the common diagonal and the auxiliary data for
varying the phases. No congruence assumption is used in normalization. -/
structure Paired (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (p : Parameters t q m N l j h ν R₀ ρ)
    {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} (Y : Equipped X p.c) : Prop where
  first : Side p.s p.r p.R p.f (2^p.T) A Y.x (central t p.n) (basic (2^p.T) Y.x.D)
  second : Side p.s p.r p.R p.f (2^p.T) B Y.y (central t p.n) (basic (2^p.T) Y.x.D)
  diagonal : LowPart p.s p.R (2^p.T) (basic (2^p.T) Y.x.D)
  many : 2^p.T ≤ Fintype.card (Stations X.L)
  few : (Fintype.card (Stations X.L) : ℝ) ≤ p.s.L
  profile : Standard l (2^p.T) Y.x.D
  common : early (2^p.T) Y.x.D = early (2^p.T) Y.y.D
  live : Packet (central t p.n) p.n (2^p.T) S U
  modifications : Assessed p.s p.r p.R p.f p.w (2^p.T) X.x.D Y.i Y.x (central t p.n) ∧
    Assessed p.s p.r p.R p.f p.w (2^p.T) X.x.D Y.i Y.y (central t p.n)

theorem pair (p : Parameters t q m N l j h ν R₀ ρ)
    (e : Action.Word A t.graph P) (e' : Action.Word B₁ q.graph Q)
    (co : Counts t h ν ρ l₀) (co' : Counts q h ν ρ l₁)
    (w : central t p.n = central q p.n)
    {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U}
    (Y : Equipped X p.c) (z : Packet (central t p.n) p.n (2^p.T) S U) :
    Paired A B₁ p Y := by
  obtain ⟨f₁,f₂⟩ := Y.units z
  obtain ⟨sz,_⟩ := p.marks _ X.size.2
  have big := p.four.trans X.size.1
  have a := X.result
  have pr := a.layout.raised Y.first.low
  have ps := a.layout.raised (Y.second.low.trans (congrArg oldPart a.equal.symm))
  have pp := p.traffic.profile co X.source Y.source a.source Y.first p.renew p.rad z p.portions
    p.length p.height
  have pq := p.traffic.profile co' X.target Y.target a.target Y.second p.renew p.rad z p.portions
    p.length p.height
  have z₁ := central_valid t p.n
  have aa := Y.first.assessed p.traffic co X.source Y.source a.source p.renew p.rad z p.portions
    p.length p.height p.cost a.layout rfl Y.blank sz z₁
  have ab := Y.second.assessed p.traffic co' X.target Y.target a.target p.renew p.rad z p.portions
    p.length p.height p.cost a.layout a.equal.symm Y.blank sz z₁
  refine ⟨side e Y.source Y.first.stock.fit rfl f₁ big sz p.renew p.rad pp
      row_zones col_zones pr rfl,
    side e' Y.target Y.second.stock.fit w.symm f₂ big sz p.renew p.rad pq
      row_zones col_zones ps (common Y.equal),
    ?_,X.size.1,sz,pr,Y.equal,z,aa,ab⟩
  apply low (j := p.k) p.traffic.positive.le
  have k₂ := p.twice
  rw [← two_mul] at k₂
  have tr := p.traffic
  have fy := Y.first.stock.fit
  rw [k₂] at tr fy pr ⊢
  exact tr.basic co Y.source fy pr

end WilliamsSSE.Paper.Normalization
end
