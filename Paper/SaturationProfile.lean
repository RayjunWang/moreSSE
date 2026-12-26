import Paper.SaturationApply

/-! # The pole calculation also applies to a signed boundary -/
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
theorem signed_profile (h : HubPole r R f z₀ w) (d : PolynomialMatrix D)
    (u : ∀ i, IP (P i)) (v : ∀ i, IP (Q i)) :
    Profile r (schur w D P Q) (normalBoundary f w P) (normalBoundary f w Q)
      (leading f r P) (leading f r Q) := by
  refine ⟨h.front u,h.front v,?_⟩
  intro i j
  have t := h.mult ((u i).mul (v j))
  have hR := h.hr.le.trans h.hrR
  rw [ev_mul h.hr.le h.hrR (poly_inside hR (u i)) (poly_inside hR (v j))] at t
  have q := (ip_limit (d i j) r).sub t
  rw [zero_sub,show f*f*(ev r (P i)*ev r (Q j)) =
      leading f r P i * leading f r Q j by simp only [leading,look,Pi.smul_apply,smul_eq_mul]; ring] at q
  exact q

omit [DecidableEq I] in
theorem profile_peak (h : Profile r D P Q x y) : ∃ b, Peak r b D := by
  have b (i j : I) : ∃ l, ∀ n, |wt r D i j n| ≤ l := by
    have p := h.matrix i j
    unfold Asym at p
    obtain ⟨a,t⟩ := p.abs.bddAbove_range
    exact ⟨a,fun n => t ⟨n,rfl⟩⟩
  choose g v using b
  obtain ⟨c,t,u⟩ := Perron.fin_bdd (fun a : I × I => g a.1 a.2)
  exact ⟨c,zero_le_one.trans t,fun i j n => (v i j n).trans (u (i,j))⟩

omit [Fintype I] [DecidableEq I] in
theorem active (h : HubPole r R f z₀ w) (u : ∀ i, IP (P i))
    (p : ∀ i, 0 < leading f r P i) (i : I) :
    ∃ a, 0 < a ∧ Asym r ((w • P) i) a := by
  have s := real_scale_limit (h.front u i) f
  rw [← Pi.smul_apply,boundary_scale h.pos] at s
  exact ⟨_,mul_pos h.pos (p i),s⟩

omit [Fintype I] in
theorem direct_pos (h : Valid (hub z₀ D P Q)) (r₀ : 0 < r) (i j : I) (n : ℕ) :
    0 ≤ rtn r D i j n := by
  have p := (h.2 (some i) (some j)).2 n
  apply mul_nonneg _ (pow_pos r₀ _).le
  simpa [hub,Matrix.one_apply] using p

end WilliamsSSE.Paper.Saturation
end
