import Paper.RealizeNames

/-! # Arbitrarily prescribed periodic action of zero sign-gyration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Marked
open WilliamsSSE.Duration
open Williams Williams.Subdivision Matrix PowerSeries
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
  {n d k m l : ℕ} {D : W I I} {i : I}

open Marker Periods Signed
variable {t : Pin J} {A : Mat m m} {P₀ : Matrix (Fin m) (Option J) ℕ}
  {x : Sheet I} {a b N : ℕ} {S U : Scalar}

variable {o : I}
open Sum Estimate
variable {L₀ : I → Bridge.Z}
variable {Y : W (Stations I) (Stations I)}
open Williams.Rounding
open Williams.Crossing Williams.Rounding.Hub
variable {s : Scale} {r R f h : ℝ} {w : Rounding.S}
  {y : Sheet (Stations I)} {Z : Scalar}

variable {p : ℕ} {ω : Extras I → ℕ} {ν ρ : ℝ} {m₀ D₀ : ℕ}

open Williams.PositiveDelay Bridge
variable {M : Type} [AddCommGroup M] [Module Bridge.Z M] {g : Fin m → M}
  {R₀ : ℝ}

open Williams.Components SG
variable {m' j c : ℕ} {B : Mat m' m'} {F : Mat m m'} {G : Mat m' m}
variable {q : Pin K} {Q₀ : Matrix (Fin m') (Option K) ℕ} {k₀ b₀ : ℕ}
  {y' : Sheet (Stations I)}

theorem realize_inert (p : Parameters t q m N l j h ν R₀ ρ)
    (lag : Lag A B F G c) (a₀ : Model (turn (ints A)) g)
    (z₀ : Tail A N) (e : Action.Word A t.graph P₀) (e' : Action.Word B q.graph Q₀)
    (u : Ample l t) (v : Ample l q) (r₁ : N ≤ l)
    (p₀ : Perron.Data t h ν R₀) (w₀ : Perron.returns t = Perron.returns q)
    (co : Counts t h ν ρ m₀) :
    Decoration.Inert N A g (Equiv.refl _) := by
  have w := central_eq w₀ p.n
  obtain ⟨S,U,z,X,⟨Y⟩⟩ := p.sheets u v w (equal_cycles lag e e')
  have a := X.result
  have z₁ := central_valid t p.n
  obtain ⟨f₁,_⟩ := Y.units z
  obtain ⟨sz,win⟩ := p.marks _ X.size.2
  have aa := Y.first.assessed p.traffic co X.source Y.source a.source p.renew p.rad z p.portions
    p.length p.height p.cost a.layout rfl Y.blank sz z₁
  have lo := assessed_base p.twice (by positivity) p.traffic co Y.source Y.first.stock.fit
    a.layout Y.first.low Y.i p.cost
  exact normalize_inert a₀ z₀ e u p₀ X.source a.source a.layout Y.blank
    r₁ p.above (p.space.trans X.size.1) (p.four.trans X.size.1) win p.lt p.rad p.outer
    p.renew z₁ lo sz aa f₁ Y.source Y.first.stock.fit
    rfl p.twice

theorem inert [Nonempty (Fin m)] (grow : ∃ r, 0 < r ∧ Growth.Double A r)
    (ta : SG.Tail A N) (a : Model (turn (ints A)) g) :
    Decoration.Inert N A g (Equiv.refl _) := by
  have lag : Lag A A 1 1 0 := ⟨by simp,by simp,by simp,by simp⟩
  obtain ⟨L,H,_,_,_,_,t,q,P,Q,l,y,ν,R,u,b,j,e,e',k,u₁,u₂,w⟩ :=
    Perron.joint lag grow grow N
  obtain ⟨_,_,_,co,_,⟨r⟩⟩ := Timing.feasible u₁ u₂ w m N
  exact realize_inert r lag a ta e e' u₁ u₂ k w.source w.equal co

end WilliamsSSE.Paper.Marked
end
