import Paper.TrackingDisk

/-! # Synchronized integral tracking with the prescribed two endpoints -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Tracking
open Williams Williams.Rounding Williams.Rounding.Numerical Filter
variable {I : Type} [Fintype I] [DecidableEq I] {r d e a δ : ℝ} {m k : ℕ}
  {F H : ℝ → (Matrix I I Rounding.S)ˣ} {X Y : (Matrix I I Rounding.S)ˣ}
  {t : ℕ → ℝ}
local notation "J" => Set.Icc (0:ℝ) 1
local notation "G" => (Matrix I I Rounding.S)ˣ

/-- Both targets are the paths in the statement, with the right error
measured by H(t)⁻¹ Y. The mesh is chosen before the degree and tolerance
of the corrections, whose eight polynomial parameters each cost at most ε/8. -/
theorem integral (hr : 0 < r) (hr' : r < 1) (hk : 0 < k) (s : I)
    (cap : 24*(scale r (Fintype.card I)^16*r^k) ≤ 1)
    (u : Rounding.Elementary k X) (v : Rounding.Elementary k Y)
    (h : WeightedPath r k F X) (g : WeightedPath r k H Y) :
    ∃ δ > 0, ∀ m t, Partition m t → Fine m t δ → ∀ l : ℕ, ∀ ε > 0,
      Coupled r k (12*(scale r (Fintype.card I)^16*r^k))
        (fun i => F (t i)) (fun i => (H (t i))⁻¹) l (ε/8) 0 1 1 m X Y := by
  have d : 0 ≤ (1/2:ℝ)/(1-r) := div_nonneg (by norm_num) (sub_nonneg.mpr hr'.le)
  obtain ⟨z,ok,e⟩ := allowed hr hr' hk (c := scale r (Fintype.card I))
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (le_add_of_nonneg_right d))
    (le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16)) (le_add_of_nonneg_right d))
    (le_add_of_nonneg_left (by positivity)) (by linarith)
  obtain ⟨a,ha,hl⟩ := left z ok s u h
  obtain ⟨b,hb,hright⟩ := left z ok s v.inv (reverse hr.le g)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro m t p f l ε hε
  have he : 0 < ε/8 := by positivity
  have j := synchronize hr.le (by rw [e]; linarith)
    (hl m t p (f.relax (min_le_left _ _)) l _ he)
    (hright m t p (f.relax (min_le_right _ _)) l _ he)
    (Rounding.Elementary.one k) (Rounding.Elementary.one k)
  rwa [inv_one, inv_inv,e] at j

end WilliamsSSE.Paper.Tracking
end
