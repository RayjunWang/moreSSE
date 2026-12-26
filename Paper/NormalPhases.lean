import Paper.NormalRotate

/-! # Uniform bounds for any allowed permutation and phase assignment -/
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


theorem rotated (o : Endpoint s r R f k z w L₀ A u) (init : Model (turn (ints A)) u)
    (h : Cut p (series ∘ L₀) d e) (pole : HubPole r R f (series z) w)
    (hi : 0 < k) (vr : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r o.q.entrance) (leading f r o.q.exit))
    (l : Zones α) (m : Zones β) (i : Separated p α) (j : Separated p β)
    (eqn : schur w o.q.D o.q.entrance o.q.exit = start (series ∘ L₀)-H)
    (a : (L₀ ∘ p.switch) ∘ σ = L₀) (y : Depth.Word 1 (permMatrix σ Z)) :
    ∃ (o' : Endpoint s r R f k z w L₀ A u)
      (p₀ : Linked k (refMat L₀ z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
        p₀.first = refMove (p.undo d e Polynomial.X) σ ∧ Profiled s r R f k w (series ∘ L₀) o'.q := by
  obtain ⟨q',⟨g⟩,v,big⟩ := cut_integral h pole o.ready.graph o.ready.enter o.ready.leave
    hi vr n t l m i j eqn (fun _ => polynomial _)
  have pr := g.primitive (by rw [det_transpose,p.shift_det]) o.primitive
  obtain ⟨b⟩ := expand (code_finite g.source)
  obtain ⟨x,r,c⟩ := g.route pr b o.b (o.route.model init)
  obtain ⟨b',x',r',s'⟩ := shift_route b σ x
  have v' := ready_rename v σ
  have d' := big.rename σ
  rw [show ((series ∘ L₀) ∘ p.switch) ∘ σ = series ∘ L₀ from
    congrArg (fun x => series ∘ x) a] at v' d'
  obtain ⟨P,hP⟩ := Phase.tracking (g := coreNames o.x) (v := coreNames x') g
    (p.undo_word _ _ _) (transpose_word (p.word _ _ _)) y (h.low a z) (by rw [← c,← s'])
  exact ⟨⟨renum q' σ,b',x',v',primitive_rename pr σ,(o.route.join r).join r'⟩,P,hP,d'⟩

/-- The linked change realizes the delay on each eligible orbit with uniform
bounds that do not depend on the lengths or number of the chosen delays. -/
def Uniform (o : Endpoint s r R f k z w L₀ A u) : Prop :=
  ∀ (δ : I → ℕ) (σ : Perm I), Admissible L₀ δ → L₀ ∘ σ = L₀ →
    ∃ (o' : Endpoint s r R f k z w L₀ A u)
      (t : Linked k (refMat L₀ z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
      Performs L₀ z t.first δ σ ∧ Profiled s r R f k w (series ∘ L₀) o'.q

theorem uniform (v : Palette L₀ α β)
    (init : Model (turn (ints A)) u) (pole : HubPole r R f (series z) w)
    (hi : 0 < k) (vr : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r o.q.entrance) (leading f r o.q.exit))
    (l : Zones α) (m : Zones β)
    (eqn : schur w o.q.D o.q.entrance o.q.exit = start (series ∘ L₀)-H) :
    Uniform o := by
  intro δ σ h a
  let p := v.pairs h
  obtain ⟨e,b⟩ := v.cut h
  obtain ⟨τ,c,y⟩ := correction (p.exchange * σ) v.distinct
  have x : (L₀ ∘ p.switch) ∘ ⇑(p.exchange * σ * τ) = L₀ := by
    funext i
    change L₀ (p.switch (p.switch (σ (τ i)))) = L₀ i
    rw [p.twice,show L₀ (σ (τ i)) = L₀ (τ i) from congrFun a _]
    rcases v.unchanged c i with r|⟨r,j⟩
    · rw [r]
    · rw [r,j]
  have r : Separated p α := fun j => v.rows _ (h.ne _ j.property)
  have r' : Separated p β := fun j => v.cols _ (h.ne _ j.property)
  obtain ⟨o',q,w,b'⟩ := rotated o init b pole hi vr n t l m r r' eqn x y
  refine ⟨o',q,?_,b'⟩
  rw [w]
  refine b.effective (z := z) (δ := δ) (fun _ => rfl) ?_ a τ (v.unchanged c)
  intro i g
  exact Nat.eq_zero_of_not_pos fun v => g ⟨i,v⟩ rfl

end WilliamsSSE.Paper.Normalization
end
