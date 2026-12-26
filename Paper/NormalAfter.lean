import Paper.NormalRestore

/-! # Returning from a phase instruction to the actual diagonal part -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Matrix
open Williams.Subdivision Williams.Action Williams.Rounding.Hub Bridge
open Williams.PositiveDelay Phase
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type} [AddCommGroup M] [Module Z M]
  {q q' : Board I} {z : Z} {P Q : Matrix I I Z}
  {s : Estimate.Scale} {h r R f : ℝ} {k m n : ℕ} {w : S} {L : I → S}
  {g : Slots I → M} {σ : Equiv.Perm I}

open Equiv
variable {i j a b : I}

open Detection
open Williams.Restriction.Truncation
variable {L₀ : I → Z} {v : Slots I → M}

variable {p : Matching I J} {d e : J → ℕ}

open Estimate
open scoped Matrix
variable {z₀ : Z}
variable [Fintype K] [DecidableEq K] {A : Matrix K K ℕ} {u : K → M}
  {H : Matrix I I S} {α β : I → ℤ}

variable {δ ε : I → ℕ} {N : ℕ}

variable {o : Endpoint s r R f k z w L₀ A u}


theorem presentation_of_endpoint (o : Endpoint s r R f k z w L₀ A u)
    (sz : 4 ≤ Fintype.card I) : Presented A o.q z := by
  apply present o.ready.graph o.primitive sz
  intro Y
  obtain ⟨_,_,a,_⟩ := o.route
  obtain ⟨_,_,_,b,_⟩ :=
    (Action.Marked.id (code_finite o.ready.graph) (marks I)).realize Y o.b
  exact ⟨_,a.join b⟩

/-- Uniform data without the auxiliary monomial in the diagonal.
The coordinate count, corrected labels and the leading vectors all refer
to the same board. -/
structure After (s : Scale) (r R f : ℝ) (k : ℕ) (A : Matrix K K ℕ)
    (q : Board I) (z : Z) (w : S) (v : I → S) : Prop where
  full : Presented A q z
  enter : Slow k q.entrance
  leave : Slow k q.exit
  terms : ∃ H, 1 - schur w q.D q.entrance q.exit = diagonal v + H ∧
    HighPart s r R k H (leading f r q.entrance) (leading f r q.exit) ∧
    ∃ d : Polynomial ℝ, PowerSeries.constantCoeff (d:S) = 1 ∧
      ∀ i j, ∃ p : Polynomial ℝ, (d:S) *
        (H - poleTerm r k (leading f r q.entrance) (leading f r q.exit)) i j = (p:S)

theorem after {Z₀ : Duration.Scalar} (v : Duration.Valid Z₀)
    (z' : Duration.center Z₀ = z)
    (v₀ : Renewal s r R f (Duration.lift Z₀ () ()) w n) (rad : Radii s r R k)
    (sz : 4 ≤ Fintype.card I) (dim : (Fintype.card I:ℝ) ≤ s.L)
    (cap : R^k ≤ s.val 2 (-300)) (i : I)
    (o : Endpoint s r R f k z w L₀ A u)
    (pr : Profiled s r R f k w (series ∘ L₀) o.q)
    (V : I → S) (ip : ∀ j, IP (V j))
    (eq : start (series ∘ L₀) = start V - single i i (PowerSeries.X^k)) :
    After s r R f k A o.q z w V := by
  subst z
  obtain ⟨H,sch,h⟩ := restore_profile rad cap i pr V eq
  have pol := v₀.pole
  rw [← Duration.center_eq v] at pol
  have up (i j : I) (n : ℕ) : part r (H i j) n ≤ s.val 2 20 :=
    (le_abs_self _).trans (((h.cells i j).peak.parts n).trans
      (s.mono _ (by unfold level; decide)))
  refine ⟨presentation_of_endpoint o sz,o.ready.enter,o.ready.leave,
    H,?_,high_board (B := o.q) pol o.ready.graph ip sch rad dim
      (h.safe (by decide) (by decide)) up,
    rational k r v (clear_board (B := o.q) v o.ready.graph ip sch v₀.pole.inv) _ _⟩
  rw [sch,diag_eq]
  abel

end WilliamsSSE.Paper.Normalization
end
