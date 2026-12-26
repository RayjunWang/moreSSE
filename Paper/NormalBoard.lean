import Paper.NormalRational

/-! # Mark generators, a unimodular column and the full determinant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Estimate Duration PowerSeries
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : Scale} {r R f : ℝ} {w : Rounding.S}
  {n d m k l j p c N B T D : ℕ}
  {Z T₀ U : Scalar} {x : Sheet I}
  {H : Matrix I I Rounding.S} {a b : I → ℝ}

open Williams.Subdivision Williams.PositiveDelay Bridge
variable {A : Matrix J J ℕ} {z : Bridge.Z} {b₀ : Board I}


/-- The presentations here use integer polynomials, including the marked
coordinate in the *full* cokernel. -/
structure Presented (A : Matrix J J ℕ) (B : Board I) (z : Bridge.Z) : Prop where
  positive : ∀ Y : Expansion (code (B.graph z)), ∃ P, Action.Word A Y.graph P
  determinant : (B.matrix z).det = (turn (ints A)).det
  generate : Marks.Spans Bridge.Z Finset.univ (generators (B.matrix z) ∘ Sum.inl)
  anchor : ∀ i : I, Marks.Anchor i (1-z) (B.input.col ())

theorem transfer_free {M : Type} [AddCommGroup M] [Module Bridge.Z M]
    [Module.IsTorsionFree ℤ M] {g : I → M} {N : Matrix I I Bridge.Z}
    (m : Model N g) : Module.IsTorsionFree ℤ (Coker N) := by
  have c := canonical N
  refine ⟨fun a ha => ?_⟩
  intro x y e
  change a • x = a • y at e
  obtain ⟨u,hu⟩ := c.spans (x-y)
  have q : Marks.ev (generators N) ((a : Bridge.Z) • u) = 0 := by
    rw [Bridge.evaluate,map_smul,← Bridge.evaluate,hu,Int.cast_smul_eq_zsmul,smul_sub,e,sub_self]
  have d := (m.exactness _).mpr ((c.exactness _).mp q)
  rw [Marks.ev_smul,Int.cast_smul_eq_zsmul] at d
  apply sub_eq_zero.mp
  rw [← hu]
  exact (c.exactness _).mpr ((m.exactness _).mp ((smul_eq_zero.mp d).resolve_left ha.ne_zero))

theorem present (v : Rounding.Hub.Valid (b₀.graph z)) (u : b₀.Primitive z)
    (sz : 4 ≤ Fintype.card I)
    (f : ∀ Y : Expansion (code (b₀.graph z)), ∃ P, Action.Word A Y.graph P) :
    Presented A b₀ z := by
  refine ⟨f,?_,?_,fun i => Marks.unit_anchor Stability.poly_dim sz u.enter i⟩
  · obtain ⟨Y⟩ := nonempty_code v
    obtain ⟨P,e⟩ := f Y
    have d := canonical (turn (ints A))
    have g := (Route.forward _ e).model d
    rw [← (core_result_board v g).2]
    exact same_det g d
  · obtain ⟨Y⟩ := nonempty_code v
    obtain ⟨_,e⟩ := f Y
    have d := canonical (turn (ints A))
    have g := (Route.forward _ e).model d
    let := d.torsionFree
    let := transfer_free (core_result_board v g).1
    have a := canonical (b₀.matrix z)
    rw [write_names (generators (b₀.matrix z))] at a
    exact Marks.marks_span rfl a.exactness a.spans u.leave

theorem presented {K : Type} [Fintype K] [DecidableEq K]
    {t : Marker.Pin K} {P : Matrix J (Option K) ℕ}
    (e : Action.Word A t.graph P)
    (o : Origin t n x) (q : Fit k d p c T₀ U x)
    (h : central t n = Z) (u : x.board.Primitive (center Z))
    (sz : 4 ≤ Fintype.card I) :
    Presented A x.board (center Z) := by
  have vz : Duration.Valid Z := by rw [← h]; exact central_valid _ _
  apply present (q.graph vz) u sz
  intro Y
  obtain ⟨_,w⟩ := o.board q _ h Y
  exact ⟨_,e.join w⟩

end WilliamsSSE.Paper.Normalization
end
