import Paper.InterpolationReal

/-! # Mesh size controls the number of subintervals -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

/-- We use the initial segment with indices from 0 to m, allowing repetitions. -/
structure Partition (m : ℕ) (t : ℕ → ℝ) : Prop where
  first : t 0 = 0
  last : t m = 1
  unit : ∀ i ≤ m, t i ∈ J
  order : ∀ i < m, t i ≤ t (i+1)

def Fine (m : ℕ) (t : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ i < m, |t (i+1) - t i| < δ

theorem Fine.relax (f : Fine m t δ) (h : δ ≤ a) : Fine m t a :=
  fun i hi => (f i hi).trans_le h

theorem long (N : ℕ) :
    ∃ δ > 0, ∀ m t, Partition m t → Fine m t δ → N ≤ m := by
  let δ : ℝ := 1 / ((N:ℝ)+1)
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro m t p f
  have h (i : ℕ) (hi : i ≤ m) : t i ≤ (i:ℝ)*δ := by
    induction i with
    | zero => simp [p.first]
    | succ i ih =>
      have g := (le_abs_self _).trans (f i hi).le
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [ih (Nat.le_of_succ_le hi)]
  have h₁ := h m le_rfl
  rw [p.last, show (m:ℝ)*δ = (m:ℝ)/((N:ℝ)+1) by unfold δ; rw [← mul_div_assoc, mul_one],
    le_div_iff₀ (by positivity), one_mul] at h₁
  have h₂ : (N:ℝ) ≤ m := by linarith
  exact_mod_cast h₂

end WilliamsSSE.Paper.Tracking
end
