import Paper.CollarPolynomial
import Paper.FactorToll

/-! # Applying the congruence comparison after a correction at zero cost -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.Congruence Matrix
open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
open Factorial
variable {N k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q A B : Matrix I I Z} {g y : I → M}

theorem corrected (hn : 0 < N) (h : N < k) (u : Saturation.Lift e v₀ A)
    (r : Relative (Truncation.aug (show 0<k by omega)) v₀)
    (b : Saturation.Lift (k:=k) e 1 B) (f : Fold N B) (l : Clean k ∅ (B*A))
    (p₀ : Elementary.layer P 0 = 1) (p₁ : Model P g) (q₁ : Model Q y)
    (z : A*P = Q) (d : Marks.cols y A = g) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H I),
      (Layers.encode hn (Stack.toll N o P Q g y)).val = push (downgrade h.le) v₀ := by
  have q₀ : Elementary.layer Q 0 = 1 :=
    z ▸ initial_mul (initial (by omega) (u.low r.1)) p₀
  have l₁ := b.mul u
  rw [one_mul] at l₁
  obtain ⟨s,δ⟩ := Saturation.model_after q₁ b.det (det_one (n:=I) (R:=Z))
    (show B*Q = B*Q*1 by rw [Matrix.mul_one])
  have v := Factorial.toll hn h l₁ r l p₀ p₁ s
    (show B*A*P=B*Q by rw [Matrix.mul_assoc,z])
    (by rw [cols_mul,δ,d])
  have w := f.rows q₀ (g:=Marks.cols y B.adjugate) (by rw [δ];exact q₁)
  rw [δ] at w
  obtain ⟨n₁,x₁⟩ := Delay.fits p₀
  obtain ⟨n₂,x₂⟩ := Delay.fits q₀
  obtain ⟨n₃,x₃⟩ := Delay.fits (initial_mul f.first q₀)
  filter_upwards [v,w,eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop n₃]
    with H γ θ l₁ l₂ l₃
  intro m o
  have c : Stack.toll N o Q (B*Q) y (Marks.cols y B.adjugate) = 0 := θ.free o
  have a := γ o
  rw [Detection.toll_sub N o (x₁.mono l₁) (x₂.mono l₂) (x₃.mono l₃) p₁ q₁ s,
    c,add_zero] at a
  exact a


end WilliamsSSE.Paper.Collar
end
