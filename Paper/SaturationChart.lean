import Paper.SaturationSafe

/-! # The new entrance amplitudes are forced positive by the return counts -/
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

structure Passage (r : ℝ) (z₀ : S) (D : Matrix I I S) (P Q : I → S) : Prop where
  data : FiniteData z₀ D P Q
  chart : Chart r D P Q
  enter : ∀ i, ∃ c, 0 < c ∧ Asym r (P i) c
  leave : ∀ i, ∃ c, 0 < c ∧ Asym r (Q i) c

omit [Fintype I] in
theorem strict_boundary (h : HubPole r R f z₀ w)
    (u : Usable r (schur w D P Q)) (c : PolynomialMatrix D)
    (v : ∀ i, IP (P i)) (l : ∀ i, IP (Q i))
    (m : ∀ i, 0 < leading f r Q i) (d : IP (1-z₀)) (b : Positive z₀) :
    Passage r z₀ (schur w D P Q) (w • P) (w • Q) := by
  have p := signed_profile h c v l
  have e : ∀ i, 0 < leading f r P i := fun i => pos_of_mul_pos_left (p.rise u i) (m i).le
  refine ⟨from_board ?_ b,⟨u.first,u.nonneg,fun i => Or.inr (active h v e i),
    fun i => Or.inr (active h l m i)⟩,active h v e,active h l m⟩
  rw [hub_board h.inv]
  rintro (_|i) (_|j)
  · exact d
  · exact (l j).neg
  · exact (v i).neg
  · exact c i j

omit [DecidableEq I] in
theorem changed_schur (T D : Matrix I I S) (P Q : I → S) (w : S) :
    schur w (T*D) (T *ᵥ P) Q = T * schur w D P Q := by
  rw [schur,schur,Matrix.mul_sub,Matrix.mul_smul,mul_vecMulVec]

theorem moved (h : HubPole r R f z₀ w) (a : Valid (hub z₀ D P Q))
    (m : ∀ i, 0 < leading f r Q i)
    (u : Usable r (T * schur w D P Q)) (t : PolynomialMatrix T) :
    Passage r z₀ (T * schur w D P Q) (T *ᵥ w • P) (w • Q) := by
  rw [← changed_schur] at u ⊢
  rw [mulVec_smul]
  apply strict_boundary h u (t.mul (at_marks a)) _ (at_exit a) m (a.1 none none)
  · simpa [hub] using a.2 none none
  intro i
  exact IP.sum _ fun j => (t i j).mul (at_entrance a j)

end WilliamsSSE.Paper.Saturation
end
