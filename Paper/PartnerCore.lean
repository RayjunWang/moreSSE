import Paper.Periods

/-! # Recurrent models within a fixed size budget -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours
open Action

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem bounded_model (A : Matrix I I ℕ) (h : Fintype.card I≤n) :
    ∃ X : RecurrentModel A, Fintype.card X.State ≤ n := by
  induction n generalizing I with
  | zero =>
    have t : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    exact ⟨⟨I,A,1,.skip _,fun x => isEmptyElim x⟩,h⟩
  | succ n ih =>
    by_cases e : Recurrent A
    · exact ⟨⟨I,A,1,.skip _,e⟩,h⟩
    unfold Recurrent at e
    obtain ⟨t,p⟩ := not_forall.mp e
    obtain ⟨R,S,u⟩ := delete_one p
    have lt : Fintype.card (Others t)<Fintype.card I :=
      Fintype.card_subtype_lt (p:=fun x => x≠t) (x:=t) (by simp)
    obtain ⟨X,hX⟩ := ih (S*R) (by omega)
    have w : Action.Word A (S*R) R := Action.Word.step _ _ u rfl
    exact ⟨⟨X.State,X.graph,R*X.forward,w.join X.path,X.live⟩,Nat.le_succ_of_le hX⟩

structure Core (A : Square) where
  graph : Square
  path : SSE A graph
  live : Recurrent graph.2
  small : graph.1 ≤ A.1

def trim (A : Square) : Core A := by
  let t := bounded_model A.2 (Fintype.card_fin A.1).le
  let X := t.choose
  let e := (Fintype.equivFin X.State).symm
  exact ⟨⟨_,X.graph.submatrix e e⟩,finite_word X.path (Equiv.refl _) e,
    Corners.rec_change X.live e,t.choose_spec⟩

variable {A B C : Square}

theorem back (s : SSE A B) : SSE B A :=
  (finite_chain _ _).mpr ((finite_chain _ _).mp s).rev

theorem join (h : ShiftEquivalent A B) (q : ShiftEquivalent B C) : ShiftEquivalent A C := by
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨l,_,g⟩ := q
  exact ⟨k+l,by omega,AtLag.join h g⟩

theorem core_pair (h : ShiftEquivalent A B) :
    ShiftEquivalent (trim A).graph (trim B).graph :=
  join (sse_implies_shiftEquivalent _ _ (back (trim A).path))
    (join h (sse_implies_shiftEquivalent _ _ (trim B).path))

end WilliamsSSE.Paper.Partners
end
