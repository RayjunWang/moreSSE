import Paper.InertContext

/-! # A distinct name for every short orbit -/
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

theorem available (q : Origin t n x) (w : Ample l t)
    (f : Fit k d a b S U x) (e : Action.Word A t.graph P₀)
    (c : Standard l k x.D) (v : Blank k x.D o) (r : N ≤ l) (s : N < k) :
    Decoration.Available N A (markedList k x.D o) := by
  intro i
  let d := i.val+1
  have md : d < k := lt_of_le_of_lt i.isLt s
  have ld : d ≤ l := le_trans i.isLt r
  let W₀ := atLen x.D d
  let H := {b : I // W₀ b b = 1}
  have card : Fintype.card H = W₀.trace := by
    rw [Fintype.card_subtype,Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro b _
    have m : W₀ b b ≤ 1 := c.small d ld md b
    change (if W₀ b b = 1 then 1 else 0) = W₀ b b
    split <;> omega
  have eq : Fintype.card (wheel d A).Base = Fintype.card H := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos d)
    rw [← count_orbits,card,q.count_at w f e c d md ld,Nat.mul_comm]
  let a := Fintype.equivOfCardEq eq
  refine ⟨⟨fun t => original (a t).val,?_⟩,fun t => c.preset_hit v md (a t).property⟩
  intro t u h
  exact a.injective (Subtype.ext (Sum.inl.inj (Sum.inl.inj h)))

theorem assign (a₀ : Assessed s r R f w k D o y Z)
    (p : Model (turn (ints A)) g) (v : Duration.Valid Z)
    (a : Slow 1 D) (hk : 0 < k) (u : Radii s r R k)
    (h : Renewal s r R f (lift Z () ()) w l)
    (dim : (Fintype.card (Stations I):ℝ) ≤ s.L)
    (x : Phase.Endpoint s r R f k (center Z) w (markedList k D o) A g)
    (e : x.q = y.board) (γ : Fin c ≃ Option (Stations I) ⊕ x.b.R)
    (early : N < k) : Decoration.Assignable N x γ := by
  obtain ⟨j⟩ := palette a hk o
  have h₀ := h.pole
  rw [← center_eq v] at h₀
  apply Decoration.assignable γ early j p h₀ hk u dim (H := residual k o y Z) _ row_zones col_zones
  · rw [e];exact a₀.equation
  rw [e];exact a₀.bound

end WilliamsSSE.Paper.Marked
end
