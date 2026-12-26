import Paper.SaturationCompare

/-! # The cut equations suffice to prescribe the label -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}
open ConnectedCut
variable {p q : Board I} {i : I}

def Fixed (P : Matrix I I Z) (i : I) : Prop :=
  ∀ j, P j i = (1 : Matrix I I Z) j i

theorem Fixed.names (h : Fixed P i) (g : Slots I → M) (x : Matrix I Unit Z) :
    Marks.cols g (left P x) (.inl i) = g (.inl i) := by
  have c : (left P x).col (.inl i) = (1 : Matrix (Slots I) (Slots I) Z).col (.inl i) := by
    funext j
    rcases j with j|j
    · simpa [left,Matrix.col,Matrix.one_apply] using h j
    simp [left,Matrix.col]
  rw [Marks.cols,c]
  exact congrFun (cols_id g) (.inl i)

structure Cut (k : ℕ) (p q : Board I) (z : Z) (P : Matrix I I Z) (i : I) where
  col : Matrix I Unit Z
  row : Matrix Unit I Z
  eqn : left P col * p.matrix z = q.matrix z * right 1 row
  first : ∀ i j, reduce k (col i j) = 0
  last : ∀ i j, reduce k (row i j) = 0
  valid : Valid (q.graph z)
  dense : Star (returns q z) (.inl i)

theorem Cut.achieves (ha : PrimitiveGraph A) (a : Model (turn (ints A)) u)
    (o : Phase.Endpoint s r R f (k+k) z w L A u)
    (ne : o.labels (.inl i) ≠ 0) (t : Cut (k+k) o.q q z P i)
    (hn : 0 < N) (h : N < k) {l : SG.Vector N}
    {d : St (RingAt (k+k))} (price : Relative (aug (show 0 < k+k by omega)) d)
    (cost : push (downgrade (show N ≤ k+k by omega)) d = (Layers.encode hn l).val)
    (b : Lift e d P) (g : Fixed P i) : Obtained A l := by
  obtain ⟨m,j⟩ := Finset.exists_notMem (Finset.univ.image e)
  have k₀ : ∀ i, e i ≠ m := fun i f => j (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,f⟩)
  have x := b.cut m k₀ t.first
  have y : Lift (k:=k+k) (extend e m k₀) 1 (right 1 t.row) :=
    Lift.deep _ (off_lower _ (fun i j => Phase.divisible (t.last i j)))
  obtain ⟨model,eq⟩ := model_after (o.model a) x.det y.det t.eqn
  have eq₀ := (congrFun eq (.inl i)).symm.trans (g.names _ _)
  obtain ⟨r,c⟩ := pay _ price x y o.aug t.eqn eq
  exact realizes_lift ha a o t.valid model t.dense eq₀ ne r hn h (by rw [c];exact cost)

end WilliamsSSE.Paper.Saturation
end
