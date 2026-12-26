import Paper.NormalAll

/-! # Uniform estimates when the position on a cycle is changed -/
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


/-- The same bounds hold after each allowed change of phases. -/
def Profiled (s : Scale) (r R f : ℝ) (k : ℕ) (w : S) (L : I → S) (q : Board I) : Prop :=
  ∃ H, schur w q.D q.entrance q.exit = start L - H ∧
    Estimate.Profile s r R k 59 19 level level H
      (leading f r q.entrance) (leading f r q.exit)

theorem cut_integral (h : Cut p L d e) (pole : HubPole r R f (series z₀) w)
    (a : Valid (q.graph z₀)) (u : Slow k q.entrance) (b : Slow k q.exit)
    (hi : 0 < k) (v : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r q.entrance) (leading f r q.exit))
    (l : Zones α) (m : Zones β) (i : Separated p α) (j : Separated p β)
    (init : schur w q.D q.entrance q.exit = start L-H) (pol : ∀ i, IP (L i)) :
    ∃ q' : Board I, Nonempty (Change k z₀ q' q (p.undo d e Polynomial.X)
        (p.shift e d Polynomial.X)ᵀ) ∧
      Ready s r R f k (series z₀) w (L ∘ p.switch) q'.D q'.entrance q'.exit ∧
      Profiled s r R f k w (L ∘ p.switch) q' := by
  obtain ⟨D',T,U,g,b₀⟩ := h.finite pole a u b hi v n t l m i j init pol
  obtain ⟨q',rfl,rfl,rfl⟩ := restore_board g.steps.valid.2
  have f₁ := g.steps.valid.2
  have inc := preserved p d e pole (at_entrance a) (at_entrance f₁) g.left
  have out := preserved p e d pole (at_exit a) (at_exit f₁)
    (by rw [← transpose_transpose (p.shift e d PowerSeries.X),mulVec_transpose]
        simpa using g.right)
  have tail := shift_profile t v i j l m d e
  rw [← inc,← out] at tail
  have pr : Profiled s r R f k w (L ∘ p.switch) q' :=
    ⟨_,by rw [g.eqn,init,h.shifted],tail⟩
  rw [← p.cast_shift,← p.cast_shift] at g
  exact ⟨q',Passage.change (C₂ := (p.shift e d Polynomial.X)ᵀ) (q := q) (q' := q')
    g pole.inv (p.undo_shift d e _) u b,b₀,pr⟩

omit [Fintype I] in
theorem Profiled.rename (a : Profiled s r R f k w L q) (σ : Perm I) :
    Profiled s r R f k w (L ∘ σ) (renum q σ) := by
  obtain ⟨H,a,p⟩ := a
  refine ⟨H.submatrix σ σ,?_,fun i => p.left (σ i),fun i => p.right (σ i),
    fun i j => p.cells (σ i) (σ j)⟩
  apply Matrix.ext
  intro i j
  have t := congrArg (fun E => E (σ i) (σ j)) a
  simpa only [Matrix.submatrix_apply,Matrix.sub_apply,start,diagonal_apply,
    Equiv.apply_eq_iff_eq,Function.comp_apply] using! t

end WilliamsSSE.Paper.Normalization
end
