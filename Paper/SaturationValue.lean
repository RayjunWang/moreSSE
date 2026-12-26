import Paper.SaturationRead

/-! # Passing from reduced Steinberg words to realized labels -/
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

def Obtained (A : Mat m m) (v : SG.Vector N) : Prop :=
  ∃ (t : ℕ) (B : Mat t t) (x : Stationary.Rep A B), PrimitiveGraph B ∧
    Stationary.value N (Stationary.action x) = QuotientAddGroup.mk v

theorem realizes_lift (ha : PrimitiveGraph A) (a : Model (turn (ints A)) u)
    (o : Phase.Endpoint s r R f (k+k) z w L A u)
    (v : Valid (q.graph z)) (d : Model (q.matrix z) g)
    {j : Slots I} (b : Star (returns q z) j)
    {i : I} (eq : o.labels (.inl i) = g (.inl i)) (ne : o.labels (.inl i) ≠ 0)
    {e : Slots I ↪ ℕ} (t : Lifts e (k+k) (o.q.matrix z) (q.matrix z) o.labels g)
    (hn : 0 < N) (h : N < k) {l : SG.Vector N}
    (cost : push (downgrade (show N ≤ k+k by omega)) (t.relative (by omega)) =
      (Layers.encode hn l).val) : Obtained A l := by
  have u := Board.aug v
  obtain ⟨m,x⟩ := fits o.aug
  obtain ⟨n,y⟩ := fits u
  have z := Layers.compare_any hn h o.aug u (o.model a) d t
  obtain ⟨H,v₀,p,r⟩ := (z.and ((eventually_ge_atTop m).and (eventually_ge_atTop n))).exists
  let f := (Fintype.equivFin (Site H (Slots I))).symm
  obtain ⟨t,B,s,hb,hv⟩ := price_at ha a o v d b eq ne (x.mono p) (y.mono r) f N
  have w := (Layers.encode_bijective hn).1 (Subtype.ext ((v₀ f).trans cost))
  exact ⟨t,B,s,hb,hv.trans (congrArg _ w)⟩

end WilliamsSSE.Paper.Saturation
end
