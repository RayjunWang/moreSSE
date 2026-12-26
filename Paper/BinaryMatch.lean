import Paper.BinaryAlternation

/-! # Identification of the orbit table of the explicit two-letter word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration.Binary
open Williams Williams.PositiveDelay Matrix Stationary Periods Orbits
open WilliamsSSE.Signed (Mat)
open scoped Fin.CommRing Fin.NatCast
variable {d : ℕ} [NeZero d]

theorem from_perm {f g : Iso (wheel 1 F) (wheel 1 F)} (h : f.perm=g.perm) : f=g := by
  apply iso_ext
  intro x
  let a := (wheel 1 F).origin x
  have e : a.val=x := by
    have p := (wheel 1 F).decode x
    rw [Subsingleton.elim ((wheel 1 F).phase x) 0,Wheel.start] at p
    exact p
  rw [← e,← f.recover,← g.recover,h,Subsingleton.elim (f.displacement a) (g.displacement a)]

theorem moved (x : (wheel 1 F).Base) : (result 1).iso.perm x ≠ x := by
  intro h
  exact changes x.val (((result 1).iso.fixed_iff x).mpr ⟨h,Subsingleton.elim _ _⟩)

theorem explicit_word : ∃ x y : (wheel 1 F).Base, x ≠ y ∧
    inspect 2 result = request x y ∧
    Delayed F F 0 F result ∧ Models (equiv (action (tickRep F))).toLinearMap F 0 := by
  classical
  obtain ⟨x,y,h,e⟩ := Finset.card_eq_two.mp (show
    (Finset.univ : Finset (wheel 1 F).Base).card=2 by rw [Finset.card_univ,fixed_count])
  have only (z : (wheel 1 F).Base) : z=x ∨ z=y := by
    have r := Finset.mem_univ z
    rwa [e,Finset.mem_insert,Finset.mem_singleton] at r
  refine ⟨x,y,h,?_,result_raw.delayed,(tickRep F).models⟩
  funext i
  fin_cases i
  · change (result 1).iso = request x y 0
    apply from_perm
    rw [(meaning x y).1]
    apply Equiv.ext
    intro z
    rcases only z with rfl|rfl
    · rw [Equiv.swap_apply_left]
      exact (only _).resolve_left (moved z)
    rw [Equiv.swap_apply_right]
    exact (only _).resolve_right (moved z)
  change (result 2).iso = request x y 1
  rw [(meaning x y).2]
  exact iso_ext restores

end WilliamsSSE.Paper.Decoration.Binary
end
