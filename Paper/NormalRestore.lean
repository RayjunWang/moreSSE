import Paper.NormalPhases

/-! # Restoring the return of length exactly K at its blank mark -/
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


open PowerSeries
variable {u₁ u₂ : I → ℝ}

omit [Fintype I] in
theorem restore (h : Estimate.Profile s r R k 59 19 level level H u₁ u₂)
    (v : Radii s r R k)
    (q : R^k ≤ s.val 2 (-300)) (o : I) :
    Estimate.Profile s r R k 60 20 level level (H + single o o (X^k)) u₁ u₂ := by
  refine ⟨fun i => (h.left i).loosen (by unfold level; decide) (by unfold level; decide),
    fun i => (h.right i).loosen (by unfold level; decide) (by unfold level; decide),?_⟩
  intro i j
  rw [Matrix.add_apply,single_apply]
  split
  · have t := v.reserved q
    have neg : Debit s r R k (-298) (-(X^k)) :=
      ⟨t.deep.neg,t.peak.neg,by rw [mul_neg]; exact t.clear.neg⟩
    rw [← sub_neg_eq_add]
    exact (h.cells i j).spend v neg (by unfold level; decide) (by unfold level; decide)
  · rw [add_zero]
    exact (h.cells i j).loosen (by unfold level; decide) (by unfold level; decide)


omit [Fintype I] in
theorem restore_profile (v : Radii s r R k)
    (cap : R^k ≤ s.val 2 (-300)) (o : I) (a : Profiled s r R f k w L q)
    (base : I → S) (eq : start L = start base - single o o (X^k)) :
    ∃ H, schur w q.D q.entrance q.exit = start base - H ∧
      Estimate.Profile s r R k 60 20 level level H
        (leading f r q.entrance) (leading f r q.exit) := by
  obtain ⟨H,h,u⟩ := a
  refine ⟨_,?_,restore u v cap o⟩
  rw [h,eq]
  abel

end WilliamsSSE.Paper.Normalization
end
