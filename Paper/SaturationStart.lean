import Paper.CutRail

/-! # A single normalized endpoint at an arbitrarily large cutoff -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Duration Marker

theorem baseline [Nonempty (Fin m)] (ha : Full A)
    (d : Model (turn (ints A)) u) (N : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : Estimate.Scale) (r R f : ℝ)
      (k : ℕ) (z : Z) (w : S) (L : I → Z) (o : Phase.Endpoint s r R f (k+k) z w L A u),
      N < k ∧ 4 ≤ Fintype.card I ∧ r < 1 ∧ HubPole r R f (series z) w ∧
        ∀ i, o.labels (.inl i) ≠ 0 := by
  have lag : Lag A A 1 1 0 := by constructor <;> simp
  obtain ⟨I,J,_,_,_,_,t,q,P,Q,l,h,ν,R₀,a,b,j,e,e',_,u₁,u₂,v⟩ :=
    Perron.joint lag ha ha N
  obtain ⟨_,_,_,co,_,⟨p⟩⟩ := Timing.feasible u₁ u₂ v m N
  have he := central_eq v.equal p.n
  obtain ⟨S,U,z,X,⟨Y⟩⟩ := p.sheets u₁ u₂ he (equal_cycles lag e e')
  have a := X.result
  have z₁ := central_valid t p.n
  obtain ⟨f₁,_⟩ := Y.units z
  obtain ⟨sz,win⟩ := p.marks _ X.size.2
  have aa := Y.first.assessed p.traffic co X.source Y.source a.source p.renew p.rad z p.portions
    p.length p.height p.cost a.layout rfl Y.blank sz z₁
  obtain ⟨o,_⟩ := aa.endpoint f₁ e Y.source Y.first.stock.fit rfl u
  have ph := p.renew.pole
  rw [← center_eq z₁] at ph
  have h₂ := p.twice
  generalize 2^p.T = k at o h₂
  subst k
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,o,p.above,p.four.trans X.size.1,win.strict,ph,?_⟩
  let link := Route.forward u e
  obtain ⟨_,en⟩ := v.source.ambient
  obtain ⟨μ,pos,live⟩ := Phase.ambient_weights v.source.start (link.model d) en u₁.1
  have left := Phase.forward v.source.start (link.symm d) pos
  intro i ne
  have t := Phase.live v.source.start o.ready d o.route left live i
  change 0 < μ.map (o.labels (.inl i)) at t
  rw [ne,map_zero] at t
  exact lt_irrefl _ t

end WilliamsSSE.Paper.Saturation
end
