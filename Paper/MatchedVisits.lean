import Paper.LiftVisits
import Paper.Arrow

/-! # An exact stationary and periodic realization at a common chart -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Williams.Restriction.Truncation Matrix
open Williams.PositiveDelay WilliamsSSE.Bridge
open Action Subdivision Rounding.Hub Polynomial
variable {I J K M Λ : Type} {k n m r N : ℕ} [AddCommGroup M] [Module Z M]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {g : I → M} {f : J → M} {x : K → M}
  {α : Fin m ≃ I} {β : Fin n ≃ J} {γ : Fin r ≃ K}
  {u : Periods.Moves (number A α) (number B β)} {v : Periods.Moves (number B β) (number C γ)}
variable [Fintype I] [Fintype J] [Fintype K]

variable [DecidableEq I] {F G : ℕ → Matrix I I ℕ}
theorem detect_arrow {a : Expansion F} {b : Expansion G}
    {x : (I ⊕ a.R) → M} {y : (I ⊕ b.R) → M} {L : Matrix I I Z}
    (d : Model (turn (ints a.graph)) x) (e : Model (turn (ints b.graph)) y)
    (act : Marks.cols (seeds y) L = seeds x)
    {W : Matrix (I ⊕ b.R) (I ⊕ a.R) ℕ}
    {α : Fin k ≃ I ⊕ b.R} {β : Fin m ≃ I ⊕ a.R}
    {u : Periods.Moves (number b.graph α) (number a.graph β)}
    (w : Actual b.graph a.graph α β n W u)
    (s : Modulo b.graph ((PowerSeries.X : S)^n • constM W) (onUnits a b (castM L))) :
    Arrow b.graph a.graph y x α β u := by
  obtain ⟨T,t⟩ := cast_surj (reduce_finite a)
  unfold onUnits at s
  rw [← t,← cast_const,← cast_const,← series_X,← map_pow series X n,← cast_smul,← cast_mul,
    ← cast_mul] at s
  refine ⟨n,W,w,?_⟩
  have p := e.of_modulo s
  rw [cols_smul,cols_mul,cols_mul] at p
  exact p.trans (by rw [show Marks.cols y (cm (ints (first I b.R))) = seeds y from rfl,
    act,recover d t])

variable {h : ℝ} {p q : Board I} {z : Z}
    {a : Expansion (code (p.graph z))} {b : Expansion (code (q.graph z))}
    {x : (Option I ⊕ a.R) → M} {y : (Option I ⊕ b.R) → M}

theorem aligned_at {j : ℕ} (early : N < k) (sz : 2*j+1 ≤ Fintype.card I)
    (four : 4 ≤ Fintype.card I) (d : Calibration k p q z h)
    (u : p.Primitive z) (v : q.Primitive z)
    (tx : Model (turn (ints a.graph)) x) (ty : Model (turn (ints b.graph)) y)
    (w : Weights M h) (l : ∀ i, 0 < w.row (coreNames x) i) (r : ∀ i, 0 < w.row (coreNames y) i)
    (rk : Module.rank ℤ M ≤ j) [Module.IsTorsionFree ℤ M]
    (e : Matched k (p.matrix z) (q.matrix z) (coreNames x) (coreNames y))
    (α : Fin m ≃ Option I ⊕ b.R) (β : Fin n ≃ Option I ⊕ a.R) :
    ∃ t, Arrow b.graph a.graph y x α β t ∧
      Observes N (paint id none b.R) (paint id none a.R) α β t := by
  have ins := (core_result_board d.source.graph tx).1
  have out := (core_result_board d.target.graph ty).1
  have corr := corrected rk sz four d u v ins out (board_det d tx ty)
    (Board.initial d.target.graph ty) e
  obtain ⟨U,act,track⟩ := realize_visits early d u.leave out.exactness corr w l r a b
  obtain ⟨n,W,t,p,o,rel⟩ := track.2 β α
  rw [Matrix.mul_one,constM_one,Matrix.one_mul] at rel
  refine ⟨t,detect_arrow tx ty (L := U.submatrix (names I) (names I)) ?_ p rel,o⟩
  rw [show seeds x = coreNames x ∘ names I by funext i;simp [coreNames],
    show seeds y = coreNames y ∘ names I by funext i;simp [coreNames],Bridge.rename,act]

end WilliamsSSE.Paper.Decoration
end
