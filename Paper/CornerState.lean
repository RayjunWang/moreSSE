import Paper.CornerQuantitative
import Paper.RouteState

/-! # A base-point preserving replacement of a corner pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {W : Type} [Finite W] {σ : Loop O →* Equiv.Perm W} {a : W}

def Same (σ : Loop O →* Equiv.Perm W) (a : W) (p q : Pair Λ z e f) :=
  ∃ v, σ v a=a ∧ p.adjust v=q

omit [Algebra ℚ E] in
theorem Pair.adjust_twice (p : Pair Λ z e f) (u v : Loop O) :
    (p.adjust u).adjust v=p.adjust (u*v) :=
  Pair.ext (mul_assoc _ _ _).symm

omit [Algebra ℚ E] [Finite W] in
theorem Same.trans {p q r : Pair Λ z e f}
    (h : Same σ a p q) (i : Same σ a q r) : Same σ a p r := by
  obtain ⟨u,t,rfl⟩ := h
  obtain ⟨v,g,rfl⟩ := i
  exact ⟨u*v,by rw [map_mul,Equiv.Perm.mul_apply,g,t],(p.adjust_twice u v).symm⟩

omit [Algebra ℚ E] [Finite W] in
theorem same_at (p : Pair Λ z e f) {u v : Loop O} (h : σ v a=σ u a) :
    Same σ a (p.adjust u) (p.adjust v) := by
  refine ⟨u⁻¹*v,?_,by rw [Pair.adjust_twice,← mul_assoc,mul_inv_cancel,one_mul]⟩
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,h,← Equiv.Perm.mul_apply,inv_mul_cancel]
  rfl

theorem recurrence (f : Equiv.Perm W) (a : W) :
    ∃ j, 0<j ∧ j ≤ Nat.card W ∧ (f^j) a=a := by
  let _ := Fintype.ofFinite W
  let g (i : Fin (Nat.card W+1)) := (f^i.val) a
  have u : ¬Function.Injective g := by
    intro i
    have h := Fintype.card_le_of_injective g i
    rw [Fintype.card_fin,Nat.card_eq_fintype_card] at h
    omega
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp u
  have y (i j : Fin (Nat.card W+1)) (t : i<j) (s : g i=g j) :
      ∃ n, 0<n ∧ n ≤ Nat.card W ∧ (f^n) a=a := by
    refine ⟨j.val-i.val,by omega,by omega,?_⟩
    apply (f^i.val).injective
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_sub_of_le t.le]
    exact s.symm
  rcases lt_or_gt_of_ne ne with h|h
  · exact y i j h eq
  exact y j i h eq.symm

end WilliamsSSE.Paper.Corner
end
