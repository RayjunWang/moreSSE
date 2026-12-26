import Paper.IndexComputed

/-!
# Divisibility in the hypotheses of the introduction
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SplitIndex
open Williams Williams.Components Stationary
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing
variable {m N d : ℕ} {A : Mat m m}

open PeriodEstimate Conjugacy
variable {r : ℝ} {x y : Fin m → ℝ}

theorem large_nontrivial (z : PerronPair A r x y) (hr : 1 < r) :
    ¬ (m = 1 ∧ A = 1) := by
  rintro ⟨e,g⟩
  subst m
  have w : Perron.realM (1 : Mat 1 1) = 1 := by
    ext i j
    simp [Perron.realM, Matrix.one_apply]
  have f := z.right
  rw [g,w,Matrix.one_mulVec] at f
  have t : x 0 < r * x 0 := by simpa only [one_mul] using mul_lt_mul_of_pos_right hr (z.pos 0)
  exact t.ne (congrFun f 0)

theorem introduction (a : PrimitiveGraph A) (z : PerronPair A r x y) (hr : 1 < r) :
    (∀ d : ℕ, (∃ i ∈ missingList A (leastCut A), i.val+1 = d) ↔
      2 ≤ d ∧ ¬ ∃ v : (edgeGraph A).X, LeastPeriod v d) ∧
    Nat.card (Partners.Fibre A) ∣ missingProduct A ∧
    Nat.card (Partners.Fibre A) * (subgroup A (leastCut A)).index ∣ missingProduct A ∧
    missingProduct A ∣ (leastCut A).factorial :=
  ⟨detects a (large_nontrivial z hr),computed_product a (large_nontrivial z hr)⟩

end WilliamsSSE.Paper.SplitIndex
end
