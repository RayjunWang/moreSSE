import Paper.ColoredCalibration
import Paper.FullColumns

/-! # A calibrated realization with the short visits recorded -/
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

variable [DecidableEq I]
variable {h : ℝ} {p q : Board I} {z : Z}
    {g₀ g₁ : Slots I → M} {U : Matrix (Slots I) (Slots I) Z}

theorem realize_visits (early : N < k) (data : Calibration k p q z h)
    (unit : Marks.JointUnit (p.output.row ()) (1-z))
    (s : Marks.Presents (q.matrix z) g₁)
    (solution : Marks.Solves k (p.matrix z) (q.matrix z) g₀ g₁)
    (w : Weights M h) (l : ∀ i, 0 < w.row g₀ i) (r : ∀ i, 0 < w.row g₁ i)
    (a : Expansion (code (p.graph z))) (b : Expansion (code (q.graph z))) :
    ∃ U : Matrix (Slots I) (Slots I) Z, Marks.cols g₁ U = g₀ ∧
      Tracked N a.graph b.graph (1 : Matrix (Option I ⊕ a.R) (Option I ⊕ a.R) ℕ)
        (1 : Matrix (Option I ⊕ b.R) (Option I ⊕ b.R) ℕ)
        (onUnits a b (read U)) (paint id none a.R) (paint id none b.R) := by
  obtain ⟨A,B,x,y,wa,wb,fa,_,rel,act⟩ := solution
  change left A x * p.matrix z = q.matrix z * right B y at rel
  change Marks.cols g₁ (left A x) = g₀ at act
  refine ⟨left A x,act,?_⟩
  rw [read_left]
  have u := Bridge.lift rel
  refine Anchored.all ?_ data.source.graph data.target.graph
    (generates_marks data.source.graph (p.bezout z unit))
    u.left u.right u.eqn (upper_action _ _) a b
  obtain ⟨E,e,he⟩ := elementary wa
  obtain ⟨F,d,hf⟩ := elementary wb
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 3) data.count)
  obtain ⟨t,u,cert,_⟩ := data.pole.test (IP.one.sub (polynomial z))
  have sign := w.signed s act l r data.source.column.pos data.target.column.pos
  have orient := sign.oriented data.pole cert data.positive.le
    (data.lt.trans data.ext).le data.target.graph
  have jet := flat fa
  rw [← two_mul] at jet
  have pair := lift rel
  rw [← he] at jet orient ⊢
  rw [← he,← hf] at pair
  exact calibrated_to_colored early data.count data.window data.positive data.lt data.ext data.pole
    data.simple data.low data.source data.target e d jet pair orient

end WilliamsSSE.Paper.Decoration
end
