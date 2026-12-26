import Paper.NormalAfter

/-! # Prescribed shifts with an unchanged strict truncation -/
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


def Changes (s : Scale) (r R f : ℝ) (k : ℕ) (z : Z) (w : S)
    (L₀ : I → Z) (A : Matrix K K ℕ) (u : K → M) (q : Board I) (V : I → S) : Prop :=
  ∃ o : Endpoint s r R f k z w L₀ A u, o.q = q ∧
    ∀ (δ : I → ℕ) (σ : Perm I), Admissible L₀ δ → L₀ ∘ σ = L₀ →
      ∃ (o' : Endpoint s r R f k z w L₀ A u)
        (t : Linked k (refMat L₀ z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
        Performs L₀ z t.first δ σ ∧ After s r R f k A o'.q z w V

open Duration Marker

theorem changes
    {Y : Sheet (Stations I)} {Z₀ S₀ U₀ : Scalar} {D : Duration.W I I}
    {d j : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {t : Pin J} {P : Matrix (Fin m) (Option J) ℕ}
    {g : Fin m → M}
    (p : Model (turn (ints A)) g) (a₀ : Assessed s r R f w k D i Y Z₀)
    (y : Y.board.Primitive (center Z₀))
    (e : Action.Word A t.graph P) (yo : Origin t n Y)
    (h₀ : Fit k d 0 0 S₀ U₀ Y) (c : central t n = Z₀)
    (v : Duration.Valid Z₀) (a : Duration.Slow 1 D)
    (hk : 0 < k) (u : Radii s r R k) (h : Renewal s r R f (Duration.lift Z₀ () ()) w j)
    (sz : 4 ≤ Fintype.card (Stations I)) (dim : (Fintype.card (Stations I):ℝ) ≤ s.L)
    (cap : R^k ≤ s.val 2 (-300)) (blank : Blank k D i)
    (low : early k Y.D = oldPart (early k D)) :
    Changes s r R f k (center Z₀) w (markedList k D i) A g Y.board (basic k Y.D) := by
  obtain ⟨x,xq⟩ := a₀.endpoint y e yo h₀ c g
  have un : Uniform x := by
    obtain ⟨pal⟩ := palette a hk i
    have pol := h.pole
    rw [← center_eq v] at pol
    apply uniform pal p pol hk u dim (H := residual k i Y Z₀) _ row_zones col_zones
    · rw [xq]; exact a₀.equation
    rw [xq]; exact a₀.bound
  refine ⟨x,xq,?_⟩
  intro δ σ ad eq
  obtain ⟨x',l,t',pr⟩ := un δ σ ad eq
  exact ⟨x',l,t',after v rfl h u sz dim cap (original i) x' pr _ (basic_ip _ _)
    (mark_start low blank)⟩

end WilliamsSSE.Paper.Normalization
end
