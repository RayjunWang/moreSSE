import Paper.SaturationStar

/-! # Both interfaces and the direct edges survive a sufficiently late cut -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open PowerSeries Filter Williams.Subdivision
variable {p q : Board I} {D B T E : Matrix I I S}
  {P Q U Y : I → S} {z₀ : S} {x y : I → ℝ} {a b l : ℝ}

variable {d : ℕ}

omit [Fintype I] in
theorem returns_star (i : I) (hr : 0 < r) (t : Passage r (series z) D P Q)
    (v : Valid (sectionAt (series z) d D P Q))
    (h : q.graph z = sectionAt (series z) d D P Q)
    (c : High r k a D) (ha : 0 < a) (l : k+2 ≤ d) (u : (1-series z)*w=1) :
    ConnectedCut.Star (returns q z) (.inl i) := by
  unfold returns
  rw [h]
  constructor
  · rintro (j|⟨⟩)
    · exact ⟨k,edge v c ha (by omega) (by omega) j i⟩
    exact some_length (i:=none) (j:=some i) v (by rw [sectionAt,out_return]; exact interface hr (t.leave i) u d)
  · rintro (j|⟨⟩)
    · exact ⟨k,edge v c ha (by omega) (by omega) i j⟩
    exact some_length (i:=some i) (j:=none) v (by rw [sectionAt,in_return]; exact interface hr (t.enter i) u d)
  exact ⟨k,edge v c ha (by omega) (by omega) i i,
    edge v c ha (by omega) (by omega) i i⟩

omit [Fintype I] in
theorem restore_cut (v : Valid (sectionAt (series z) d D P Q)) :
    ∃ q : Board I, q.graph z = sectionAt (series z) d D P Q := by
  rw [sectionAt,← Phase.direct_eq] at v ⊢
  obtain ⟨q,x,y,t⟩ := Phase.restore_board v
  exact ⟨q,by rw [Board.graph,x,y,t]⟩

omit [Fintype I] [DecidableEq I] in
theorem finite_row (u : ∀ i, Integral (P i)) (q : Slow k P) (l : k ≤ d) :
    ∃ x : I → Z, series ∘ x = P - chop d P ∧ ∀ i, Williams.Restriction.Truncation.reduce k (x i) = 0 := by
  choose x e using fun i => of_IP (Hub.Same.from_cut u d i)
  refine ⟨x,funext e,fun i => truncate_deep ?_⟩
  rw [e]
  exact (q i).sub (Slow.trim P l i)

end WilliamsSSE.Paper.Saturation
end
