import Paper.SaturationProfile

/-! # A positive radius of perturbation of the normalized return matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open PowerSeries Filter
variable {p q : Board I} {D B T E : Matrix I I S}
  {P Q U Y : I → S} {z₀ : S} {x y : I → ℝ} {a b l : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem unchanged (h : Slow k P) (w : S) (D : Matrix I I S) (Q : I → S) :
    Vanish k (schur w D P Q - D) := by
  rw [schur,sub_right_comm,sub_self,zero_sub]
  intro i j
  rw [Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,mul_comm]
  exact ((h i).mul_right _ |>.mul_right _).neg

omit [Fintype I] in
theorem initialized (h : Valid (hub z₀ D P Q)) : Jet 1 D 1 := by
  intro i j n hn
  have e := (h.2 (some i) (some j)).1 n hn
  rw [Matrix.sub_apply,← neg_sub,map_neg,neg_eq_zero]
  simpa [Matrix.one_apply,hub] using e

theorem budget (o : Phase.Endpoint s r R f (k+k) z w L A u) (hk : 0 < k)
    (h : HubPole r R f (series z) w) :
    ∃ a b, 0 < a ∧ Safe r (k+k) a b (schur w o.q.D o.q.entrance o.q.exit) := by
  have t := o.ready
  have d := unchanged t.enter w o.q.D o.q.exit
  obtain ⟨b,p⟩ := profile_peak (signed_profile h (at_marks t.graph)
    (at_entrance t.graph) (at_exit t.graph))
  refine ⟨_,b,?_,⟨?_,?_,t.positive,p⟩⟩
  · rw [s.margin]; exact s.pos _ _
  · intro i j n hn
    rw [rtn,wt_sub,d.wt_eq hn,← wt_sub]
    exact direct_pos t.graph h.hr i j n
  exact Jet.trans (Jet.lower d (show 1 ≤ k+k by omega)) (initialized t.graph)

theorem perturb (hk : 0 < k) (h : Safe r k a b D) (ha : 0 < a) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Matrix I I S, Jet k T 1 →
      Bound r δ (T-1) → Usable r (T*D) ∧ High r k (a/2) (T*D) := by
  let c : ℝ := Fintype.card I * b
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) h.peak.1
  let δ := a/2 / (c+1)
  have hδ : 0 < δ := by unfold δ;positivity
  refine ⟨δ,hδ,fun T l v => ?_⟩
  have e := l.mul (Jet.refl k D)
  rw [Matrix.one_mul] at e
  have y := h.peak.left hr.le v
  rw [Matrix.sub_mul,Matrix.one_mul] at y
  have t : (Fintype.card I : ℝ) * (b*δ) ≤ a/2 := by
    rw [← mul_assoc]
    calc
      c * δ ≤ (c+1)*δ := by gcongr; linarith
      _ = _ := mul_div_cancel₀ _ (by positivity)
  have q := h.stable hk e y t
  exact ⟨q.usable (by positivity),q.high⟩

end WilliamsSSE.Paper.Saturation
end
