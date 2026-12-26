import Paper.PartnerColour

/-! # A common name for the phase of partners of an irreducible matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours

variable {u p k l : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ} {g : I → ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {P : Matrix I K ℕ} {Q : Matrix K I ℕ}

theorem compare_paint (ha : PrimitiveGraph A) (b : Fintype.card I ≤ u)
    (hb : Recurrent B) (hc : Recurrent C)
    (s : Lag A B U V k) (t : Lag A C P Q l)
    (e : paint u A B U = paint u A C P) : Realizes B C (V*P) := by
  let f := (Fintype.equivFin I).symm
  let j := (Fintype.equivFin J).symm
  let z := (Fintype.equivFin K).symm
  have d := compare_fin (Corners.prim_change ha f) b (Corners.rec_change hb j)
    (Corners.rec_change hc z) (Corners.lag_change s f j) (Corners.lag_change t f z) e
  rw [Matrix.submatrix_mul_equiv] at d
  exact Realizes.undo j z d

theorem compare_phase (b : Fintype.card I ≤ u)
    (c : Phases g A p) (a : PrimitiveGraph (block g 0 0 (A^p)))
    (rb : Recurrent B) (rc : Recurrent C) (s : Lag A B U V k) (t : Lag A C P Q l)
    (v : slice u p A B g U = slice u p A C g P) : Realizes B C (V*P) := by
  have ar := s.raise c.positive
  have br := t.raise c.positive
  obtain ⟨x,x'⟩ := ar.align (rb.power p) c.returns
  obtain ⟨y,y'⟩ := br.align (rc.power p) c.returns
  have d := s.transfer_phases rb c x
  have e := t.transfer_phases rc c y
  have f := c.returns.filtered
  have r := d.returns.filtered
  have w := e.returns.filtered
  have z := compare_paint a ((size g 0).trans b) (recurrent_block r (rb.power p) 0)
    (recurrent_block w (rc.power p) 0) (ar.restrict f r x.filtered x'.filtered 0)
    (br.restrict f w y.filtered y'.filtered 0) v
  rw [← matched_mul 0 x'.filtered y.filtered] at z
  have q := phase_lift d e (compose (s.delay ((p-1)*k)).flip t).left (x'.mul y) z
  rw [Matrix.mul_assoc] at q
  exact (undelay _).mp q

end WilliamsSSE.Paper.Partners
end
