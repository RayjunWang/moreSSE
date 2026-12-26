import Paper.ShortSources

/-!
# Deleting source rows of zero weight preserves time
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M] {a : Fin m → M} {b : Fin n → M}
variable {h : Fin n → ℕ} {s : ℕ}

theorem Timed.cut_zero (s : Timed B b) (v : Vanish b h) : Timed (cut B h 0) b := by
  have eq : Marks.cols b (cm (ints (cut B h 0))) = Marks.cols b (cm (ints B)) := by
    funext j
    unfold Marks.cols Marks.ev
    apply Finset.sum_congr rfl
    intro i _
    by_cases z : h i ≤ 0
    · simp [Matrix.col,cm,ints,cut,show h i = 0 by omega]
    · simp [v i (by omega)]
  unfold Timed
  rwa [eq]

end WilliamsSSE.Paper.ShortEdges
end
