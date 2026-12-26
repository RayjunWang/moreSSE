import Paper.PartnerPhase

/-! # A finite palette depending only on the source matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours

variable {u p k l : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ} {g : I → ℕ}
  {U : Matrix I J ℕ} {V : Matrix J I ℕ} {P : Matrix I K ℕ} {Q : Matrix K I ℕ}

structure Frame (g : I → ℕ) (A : Matrix I I ℕ) (i : ℕ) where
  p : ℕ
  d : Cell g i → ℕ
  c : Phases d (block g i i A) p
  a : PrimitiveGraph (block d 0 0 ((block g i i A)^p))

def fixFrame (ra : Recurrent A) (a : Filtered g g A) (ia : Internal g A) (x : I) :
    Frame g A (g x) := by
  have ir := internal_block a ia (g x)
  have recA := recurrent_block a ra (g x)
  exact Classical.choice (show Nonempty (Frame g A (g x)) from by
    obtain ⟨p,d,c,t,z⟩ := find_phases recA ir ⟨x,rfl⟩
    exact ⟨⟨p,d,c,c.primitive ir t z⟩⟩)

def label (u : ℕ) (ra : Recurrent A) (B : Matrix J J ℕ) (U : Matrix I J ℕ) (x : I) :
    Palette u :=
  let g := levels A
  let i := g x
  let F := fixFrame ra (levels_filtered A) (levels_internal A) x
  slice u F.p (block g i i A) (block (advance g U) i i B) F.d (matched g (advance g U) i U)

theorem separate (b : Fintype.card I ≤ u) (ra : Recurrent A)
    (rb : Recurrent B) (rc : Recurrent C) (s : Lag A B U V k) (t : Lag A C P Q l)
    (v : label u ra B U = label u ra C P) : Realizes B C (V*P) := by
  let g := levels A
  have a : Filtered g g A := levels_filtered A
  have ia : Internal g A := levels_internal A
  obtain ⟨bh,sr⟩ := s.order a
  obtain ⟨ch,tr⟩ := t.order a
  have su := advancing g U
  have tp := advancing g P
  apply ordered_extension (compose s.flip t) rb rc bh ch (sr.mul tp) (tr.mul su)
    (s.move_internal a su sr ia rb) (t.move_internal a tp tr ia rc)
  intro i
  by_cases e : ∃ x, g x = i
  · obtain ⟨x,rfl⟩ := e
    let F := fixFrame ra a ia x
    rw [matched_mul _ sr tp]
    exact compare_phase ((size g (g x)).trans b) F.c F.a (recurrent_block bh rb _)
      (recurrent_block ch rc _) (s.restrict a bh su sr _) (t.restrict a ch tp tr _)
      (congrFun v x)
  · have j := mt (s.correspondence a su sr ra rb bh i).mpr e
    have h := mt (t.correspondence a tp tr ra rc ch i).mpr e
    exact empty_realizes (fun z => j ⟨_,z.property⟩) (fun z => h ⟨_,z.property⟩)

end WilliamsSSE.Paper.Partners
end
