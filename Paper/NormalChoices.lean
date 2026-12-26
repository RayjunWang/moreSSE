import Paper.NormalSupply

/-! # Independent choices on the two boards -/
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


open Williams.PositiveDelay Bridge
variable {A : Matrix (Fin m) (Fin m) ℕ} {B₁ : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p₀ : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p₀.n l p₀.T p₀.B (2*p₀.p) (2*p₀.p) S U} {Y : Equipped X p₀.c}


theorem Paired.phases {M : Type} [AddCommGroup M] [Module Bridge.Z M]
    {g : Fin m → M} {g' : Fin n → M}
    (u : Paired A B₁ p₀ Y)
    (e : Action.Word A t.graph P) (e' : Action.Word B₁ q.graph Q)
    (a : Model (turn (ints A)) g) (b : Model (turn (ints B₁)) g')
    (w : central t p₀.n = central q p₀.n) :
    Changes p₀.s p₀.r p₀.R p₀.f (2^p₀.T) (center (central t p₀.n)) p₀.w
      (markedList (2^p₀.T) X.x.D Y.i) A g Y.x.board (basic (2^p₀.T) Y.x.D) ∧
    Changes p₀.s p₀.r p₀.R p₀.f (2^p₀.T) (center (central t p₀.n)) p₀.w
      (markedList (2^p₀.T) X.x.D Y.i) B₁ g' Y.y.board (basic (2^p₀.T) Y.x.D) := by
  have valid := central_valid t p₀.n
  have slow := X.result.source.valid.1
  have sz := p₀.four.trans u.many
  constructor
  · exact changes a u.modifications.1 u.first.unit e Y.source Y.first.stock.fit rfl valid slow
      (by positivity) p₀.rad p₀.renew sz u.few p₀.cost Y.blank Y.first.low
  rw [Normalization.common u.common]
  exact changes b u.modifications.2 u.second.unit e' Y.target Y.second.stock.fit w.symm valid slow
    (by positivity) p₀.rad p₀.renew sz u.few p₀.cost Y.blank
    (Y.second.low.trans (congrArg oldPart X.result.equal.symm))

end WilliamsSSE.Paper.Normalization
end
