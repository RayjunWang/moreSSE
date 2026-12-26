import Paper.JointCycleTest

/-! # An irreducible source has the marked count of a primitive return -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {p : ℕ}


theorem passage {p : ℕ} (c : Phases g A p) (u : Phases h B p)
    {D : Matrix (Cell g 0) (Cell h 0) ℕ}
    (f : Action.Word (returnAt g A p) (returnAt h B p) D) :
    ∃ U, Action.Word A B U := by
  obtain ⟨x⟩ := Subdivision.expand (finite_pulse p (block g 0 0 (A^p)))
  obtain ⟨y⟩ := Subdivision.expand (finite_pulse p (block h 0 0 (B^p)))
  have a := (c.presents x).reverse.then_word
    ((lift_returns f x y).then_word ((u.presents y).weight _))
  obtain ⟨_,U,h,_⟩ := a
  exact ⟨U,h⟩

theorem cycle_model (c : Phases g A p) [NeZero p] :
    ∃ U, Action.Word A (Cycle.spin p (returnAt g A p)) U := by
  have y := Cycle.follows (p:=p) (returnAt g A p)
  have f := word_equiv (Word.skip (returnAt (Cycle.level p)
    (Cycle.spin p (returnAt g A p)) p)) (Cycle.base p _) (Equiv.refl _)
  rw [Cycle.back] at f
  exact passage c y f

theorem count_word (w : Action.Word A B U) (h : Count B n) : Count A n := by
  obtain ⟨_,_,p,_⟩ := inverse_word w
  exact ⟨h.some.transport p⟩

theorem return_count (c : Phases g A p) (t : Count (returnAt g A p) n) :
    Count A n := by
  let _ : NeZero p := ⟨c.positive.ne'⟩
  obtain ⟨_,w⟩ := cycle_model c
  exact count_word w (Cycle.count p t)

def orderAt (A : Matrix I I ℕ) (k : ℕ) : ℕ :=
  let e := (Fintype.equivFin I).symm
  rank (A.submatrix e e) (Colours.degree k)

theorem one_return (c : Phases g A p) (a : PrimitiveGraph (returnAt g A p))
    (b : Fintype.card I ≤ k) : Count A (orderAt (returnAt g A p) k) := by
  apply return_count c
  let e := (Fintype.equivFin (Cell g 0)).symm
  have h := prim_count (Corners.prim_change a e) ((Colours.size g 0).trans b)
  exact ⟨Classifier.move e h.some⟩

end WilliamsSSE.Paper.Joint
end
