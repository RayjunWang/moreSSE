import Paper.SupplyTags

/-! # The calibrated endpoint realizes every zero-cost orbit map -/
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

theorem context_inert
    (a₀ : Model (turn (ints A)) g)
    (z₀ : Tail A N) (e : Action.Word A t.graph P₀) (a₁ : Ample l t)
    (p₀ : Perron.Data t h ν R₀) (q : Origin t n x) (h₀ : Fit (k+k) d a b S U x)
    (c₀ : Standard l (k+k) x.D) (b₀ : Blank (k+k) x.D o)
    (r₁ : N ≤ l) (r₂ : N < k) (dim : 2*m+1 ≤ Fintype.card (Stations I))
    (large : 4 ≤ Fintype.card (Stations I))
    (u : Window r s.budget s.tolerance k (Fintype.card (Stations I)))
    (hr : h < r) (v : Radii s r R (k+k)) (l₀ : R ≤ R₀)
    (a₂ : Renewal s r R f (lift Z () ()) w j) (z : Duration.Valid Z)
    (low : Base R k (rho s.budget) (lowList (k+k) x.D o))
    {α : Phase.Endpoint s r R f (k+k) (center Z) w (markedList (k+k) x.D o) A g}
    {γ : Fin c ≃ Option (Stations I) ⊕ α.b.R} (fa : Decoration.Assignable N α γ) :
    Decoration.Inert N A g (Equiv.refl _) := by
  have link := Route.forward g e
  obtain ⟨_,en⟩ := p₀.ambient
  obtain ⟨μ,pos,live⟩ := Phase.ambient_weights p₀.start (link.model a₀) en a₁.1
  have left := Phase.forward p₀.start (link.symm a₀) pos
  have hq := a₂.pole
  rw [← center_eq z] at hq
  have y := mark_zero h₀.valid.1 o (show 0 < k+k by omega) z
  have d₀ := Phase.based_list y
  rw [Phase.diag_identity] at d₀
  let ctx : Phase.Context N h α A g :=
    ⟨dim,large,r₂,u,p₀.start,hr,v.order,hq,
      shared_pole e a₀ p₀ (v.positive.trans v.order).le l₀ a₀ α,
      low,a₀,a₀,μ,live,left,left,d₀⟩
  obtain ⟨pal⟩ := palette h₀.valid.1 (show 0 < k+k by omega) o
  exact Decoration.original_inert ctx fa pal
    (extend_above (q.above a₁ h₀ e c₀ b₀ z₀)) y
    (available q a₁ h₀ e c₀ b₀ r₁ (by omega))

theorem normalize_inert
    (a₀ : Model (turn (ints A)) g)
    (z₀ : Tail A N) (e : Action.Word A t.graph P₀)
    (a₁ : Ample l t) (p₀ : Perron.Data t h ν R₀)
    (x₀ : Origin t n x) (h₀ : Fit k d a b S U x) (c₀ : Standard l k x.D) (bl : Blank k x.D o)
    (r₁ : N ≤ l) (r₂ : N < k₀) (dim : 2*m+1 ≤ Fintype.card (Stations I))
    (large : 4 ≤ Fintype.card (Stations I))
    (u : Window r s.budget s.tolerance k₀ (Fintype.card (Stations I)))
    (hr : h < r) (v : Radii s r R k) (l₀ : R ≤ R₀)
    (a₂ : Renewal s r R f (lift Z () ()) w j) (z : Duration.Valid Z)
    (low : Base R k₀ (rho s.budget) (lowList k x.D o))
    (sz : (Fintype.card (Stations I):ℝ) ≤ s.L)
    (l₁ : Assessed s r R f w k x.D o y Z)
    (p₁ : y.board.Primitive (center Z))
    (y₁ : Origin t n y)
    (b₁ : Fit k d 0 0 S U y)
    (t₁ : central t n = Z) (k₂ : k = k₀+k₀) :
    Decoration.Inert N A g (Equiv.refl _) := by
  subst k
  obtain ⟨α,ex⟩ := l₁.endpoint p₁ e y₁ b₁ t₁ g
  let γ := (Fintype.equivFin (Option (Stations I) ⊕ α.b.R)).symm
  exact context_inert a₀ z₀ e a₁ p₀ x₀ h₀ c₀ bl r₁ r₂ dim large u hr v l₀ a₂ z low
    (assign l₁ a₀ z h₀.valid.1 (by omega) v a₂ sz α ex γ (by omega))

end WilliamsSSE.Paper.Marked
end
