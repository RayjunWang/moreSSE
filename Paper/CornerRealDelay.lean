import Paper.CornerObserve

/-! # The same delay works for finite nonnegative real combinations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

variable {J T : Type} [Fintype J] [DecidableEq J] [Fintype T]
  {A : Matrix J J ℕ} {φ : E →ₗ[ℚ] Matrix J J ℚ} {K α γ : ℕ}
  {S : Type} [AddCommGroup S] {τ : E → S}

def realBoard : Matrix J J ℚ →+* Matrix J J ℝ := (Rat.castHom ℝ).mapMatrix

theorem real_sum {D : Matrix J J ℚ} {c : T → ℝ} {U : T → Matrix J J ℚ}
    (p : ∀ t, Rounding.Good D k (U t)) (q : ∀ t, 0 ≤ c t) (i j : J) :
    0 ≤ (realBoard D ^ k * ∑ t, c t • realBoard (U t)) i j := by
  rw [Matrix.mul_sum,Matrix.sum_apply]
  apply Finset.sum_nonneg
  intro t _
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← map_pow,← map_mul]
  apply mul_nonneg (q t)
  change 0 ≤ (((D^k * U t) i j : ℚ) : ℝ)
  exact_mod_cast (p t i j)

theorem Observation.real_combinations (w : Observation Λ o A φ α γ)
    (p : Sees A φ e f τ) {v : T → Fraction e f} (h : ∀ t, Small Λ o K τ (v t))
    {c : T → ℝ} (q : ∀ t, 0 ≤ c t) :
    let d := delayAt (Fintype.card J) s α γ K
    (∀ i j, 0 ≤ (realBoard (timeOf A)^d *
        ∑ t, c t • realBoard (φ (v t).forward)) i j) ∧
    (∀ i j, 0 ≤ (realBoard (timeOf A)^d *
        ∑ t, c t • realBoard (φ (v t).back)) i j) :=
  ⟨real_sum (fun t => (w.piece p _ (h t)).1) q,real_sum (fun t => (w.piece p _ (h t)).2) q⟩

end WilliamsSSE.Paper.Corner
end
