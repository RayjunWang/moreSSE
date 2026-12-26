import Paper.NormalDiagonal

/-! # The unmodified low part and the exact decomposition at an endpoint -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Estimate Duration PowerSeries
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Scale} {r R f : ℝ} {w : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {Z T₀ U : Scalar} {x : Sheet I}
  {H : Matrix I I Rounding.S} {a b : I → ℝ}

open Williams.Subdivision Williams.PositiveDelay Bridge
variable {A : Matrix J J ℕ} {z : Bridge.Z} {b₀ : Board I}


structure Side (s : Scale) (r R f : ℝ) (k : ℕ) (A : Matrix J J ℕ)
    (x : Sheet I) (Z : Scalar) (v : I → Rounding.S) : Prop where
  full : Presented A x.board (center Z)
  unit : x.board.Primitive (center Z)
  enter : Duration.Slow k x.A
  leave : Duration.Slow k x.B
  low : v = basic k x.D
  split : lift (x.returns Z) = Matrix.diagonal v + highPart k x Z
  tail : HighPart s r R k (highPart k x Z)
    (leading f r x.board.entrance) (leading f r x.board.exit)
  rational : ∃ q : Polynomial ℝ, constantCoeff (q : Rounding.S) = 1 ∧
    ∀ i j, ∃ p : Polynomial ℝ, (q : Rounding.S) *
      (highPart k x Z - poleTerm r k (leading f r x.board.entrance)
        (leading f r x.board.exit)) i j = (p : Rounding.S)

theorem side {K : Type} [Fintype K] [DecidableEq K]
    {t : Marker.Pin K} {P : Matrix J (Option K) ℕ}
    (e : Action.Word A t.graph P)
    (o : Origin t n x) (q : Fit k d p c T₀ U x)
    (h : central t n = Z) (u : x.board.Primitive (center Z))
    (sz : 4 ≤ Fintype.card I) (dim : (Fintype.card I:ℝ) ≤ s.L)
    (v : Renewal s r R f (lift Z () ()) w m) (rad : Radii s r R k)
    {α β : I → ℤ}
    (pr : Profile s r R k 6 14 α β (highPart k x Z) (leading f r x.board.entrance)
      (leading f r x.board.exit))
    (a : Zones α) (b : Zones β) (g : Standard l k x.D)
    {V : I → Rounding.S} (eq : V = basic k x.D) :
    Side s r R f k A x Z V := by
  have z : Duration.Valid Z := by rw [← h]; exact central_valid _ _
  subst V
  exact ⟨presented e o q h u sz,u,q.lateA,q.lateB,rfl,split_returns q g z v.pole.inv,
    high v rad pr a b q z g dim,
    rational k r z (clear_high q z g v.pole.inv) _ _⟩

end WilliamsSSE.Paper.Normalization
end
