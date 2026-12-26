import Paper.SaturationStart
import Paper.ComparisonPad

/-! # From a lift on the returning symbols to a primitive partner with the specified price -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Subdivision Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation WilliamsSSE.Delay Filter ConnectedCut
variable {p q : Board I} {g : Slots I → M}

def returns (q : Board I) (z : Z) (n : ℕ) :=
  (code (q.graph z) n).submatrix (names I).symm (names I).symm

omit [Fintype I] in
theorem return_coeff (v : Valid (q.graph z)) : Phase.Rail.Reads (returns q z) (q.matrix z) := by
  unfold returns
  rw [← Board.read_matrix] at v ⊢
  exact Phase.Rail.reads _ _ v

omit [Fintype I] [DecidableEq I] in
theorem home_mark {H : ℕ} (o : Fin m ≃ Site H I) (i : I) (g : I → M) :
    (labels H g ∘ o) (o.symm (home H,i)) = g i := by
  rw [Function.comp_apply,o.apply_symm_apply]
  exact congrFun (labels_base H g) i

theorem price_at (ha : PrimitiveGraph A) (a : Model (turn (ints A)) u)
    (o : Phase.Endpoint s r R f (k+k) z w L A u)
    (v : Valid (q.graph z)) (d : Model (q.matrix z) g)
    {j : Slots I} (b : Star (returns q z) j)
    {i : I} (eq : o.labels (.inl i) = g (.inl i)) (ne : o.labels (.inl i) ≠ 0)
    {H : ℕ} (h : Fits H (o.q.matrix z)) (l : Fits H (q.matrix z))
    (e : Fin n ≃ Site H (Slots I)) (N : ℕ) :
    ∃ (t : ℕ) (B : Mat t t) (x : Stationary.Rep A B), PrimitiveGraph B ∧
      Stationary.value N (Stationary.action x) =
        QuotientAddGroup.mk (Stack.toll N e (o.q.matrix z) (q.matrix z) o.labels g) := by
  obtain ⟨C,y,P⟩ := o.numbered a h e
  obtain ⟨t,B,u',D,y',hb,d',Q⟩ := model_at b (return_coeff v) d l e
  let i' := e.symm (home H,Sum.inl i)
  have f := home_mark e (.inl i) o.labels
  have r := home_mark e (.inl i) g
  obtain ⟨x,z⟩ := Orientation.compared N ha hb a d' P Q i' i' (f.trans (eq.trans r.symm))
    (fun a => ne (f.symm.trans a))
  rw [y,y'] at z
  exact ⟨t,B,x,hb,z⟩

end WilliamsSSE.Paper.Saturation
end
