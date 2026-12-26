import Paper.ComparisonPalette

/-! # Separating by phase and by recurrent component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparisons
open Williams Williams.Components WilliamsSSE.Signed WilliamsSSE.Actions WilliamsSSE.SG WilliamsSSE.Growth

variable {u p k l : ℕ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {g : I → ℕ}
  {U W : Matrix I J ℕ} {V Z : Matrix J I ℕ}

omit [DecidableEq I] in
theorem size (g : I → ℕ) (i : ℕ) : Fintype.card (Cell g i) ≤ Fintype.card I :=
  Fintype.card_le_of_injective (fun x : Cell g i => x.val) Subtype.val_injective

def slice (u p : ℕ) (A : Matrix I I ℕ) (B : Matrix J J ℕ) (g : I → ℕ)
    (U : Matrix I J ℕ) : Palette u :=
  paint u (block g 0 0 (A^p)) (block (advance g U) 0 0 (B^p))
    (matched g (advance g U) 0 U)

theorem at_phase (lift : FiniteMixing) (b : Fintype.card I ≤ u)
    (c : Phases g A p) (a : PrimitiveGraph (block g 0 0 (A^p)))
    (rb : Recurrent B) (s : Lag A B U V k) (t : Lag A B W Z l)
    (e : mask U = mask W) (v : slice u p A B g U = slice u p A B g W) :
    Realizes A A (U*Z) := by
  have ar := s.raise c.positive
  have br := t.raise c.positive
  obtain ⟨x,x'⟩ := ar.align (rb.power p) c.returns
  obtain ⟨y,y'⟩ := br.align (rb.power p) c.returns
  unfold slice at v
  rw [← same_names e] at y y' v
  have d := s.transfer_phases rb c x
  have f := c.returns.filtered
  have r := d.returns.filtered
  have z := primitive lift a ((size g 0).trans b) (block (advance g U) 0 0 (B^p))
    (ar.restrict f r x.filtered x'.filtered 0) (br.restrict f r y.filtered y'.filtered 0) v
  rw [← matched_mul 0 x.filtered y'.filtered] at z
  have q := phase_lift c c (compose s (t.delay ((p-1)*l)).flip).left (x.mul y') z
  rw [← Matrix.mul_assoc,← commute s.left,Matrix.mul_assoc] at q
  exact (undelay _).mp q

theorem phase (lift : FiniteMixing) (b : Fintype.card I ≤ u)
    (ra : Recurrent A) (rb : Recurrent B) (ia : Communicates A) (o : I) :
    ∃ f : Matrix I J ℕ → Palette u, Separates A B (fun U => (mask U, f U)) := by
  obtain ⟨p,g,c,t,z⟩ := find_phases ra ia o
  refine ⟨slice u p A B g,?_⟩
  intro U W V Z k l s q e
  exact at_phase lift b c (c.primitive ia t z) rb s q (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem one_cell (lift : FiniteMixing) (b : Fintype.card I ≤ u)
    (ra : Recurrent A) (rb : Recurrent B) (a : Filtered g g A) (ia : Internal g A)
    (x : I) : ∃ f : Matrix I J ℕ → Palette u,
      ∀ {U W : Matrix I J ℕ} {V Z : Matrix J I ℕ} {k l : ℕ},
      Lag A B U V k → Lag A B W Z l → mask U = mask W → f U = f W →
      Realizes (block g (g x) (g x) A) (block g (g x) (g x) A)
        (matched g g (g x) (U*Z)) := by
  let i := g x
  have ir := internal_block a ia i
  have recA := recurrent_block a ra i
  obtain ⟨p,d,c,t,z⟩ := find_phases recA ir ⟨x,rfl⟩
  let f (U : Matrix I J ℕ) :=
    slice u p (block g i i A) (block (advance g U) i i B) d (matched g (advance g U) i U)
  refine ⟨f,?_⟩
  intro U W V Z k l s q e v
  obtain ⟨bh,r⟩ := s.order a
  have y := (q.order a).2
  have w := advancing g W
  unfold f at v
  rw [← same_names e] at y w v
  rw [matched_mul _ (advancing g U) y]
  have me : mask (matched g (advance g U) i U) = mask (matched g (advance g U) i W) :=
    funext fun j => funext fun k => congrFun (congrFun e j.val) k.val
  exact at_phase lift ((size g i).trans b) c (c.primitive ir t z) (recurrent_block bh rb i)
    (s.restrict a bh (advancing _ _) r i) (q.restrict a bh w y i) me v

end WilliamsSSE.Paper.Comparisons
end
