import Paper.CornerBlend

/-! # Addition, multiplication and height control for convex combinations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

theorem limited.add (a : limited o H x) (b : limited o B y) : limited o (H+B) (x+y) := by
  intro i
  rw [map_add,Finsupp.add_apply,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (a i) (b i))

theorem Rounded.zero : Rounded Λ o I e H 0 :=
  Blend.here ⟨Submodule.zero_mem _,Λ.zero_mem,by intro i;simp⟩

theorem Rounded.mono (a : Rounded Λ o I e H x) (p : H≤B) : Rounded Λ o I e B x := by
  intro Q t h
  exact a Q t fun u q => h u ⟨q.1,q.2.1,fun i => (q.2.2 i).trans (by exact_mod_cast p)⟩

theorem Rounded.member (a : Rounded Λ o I e H x) : x ∈ partOf I e := by
  apply a (fun v => v ∈ partOf I e) _ (fun _ q => q.1)
  exact fun _ _ p q _ _ _ => Submodule.add_mem _ (Submodule.smul_mem _ _ p) (Submodule.smul_mem _ _ q)

theorem Rounded.add (a : Rounded Λ o I e H x) (b : Rounded Λ o I e B y) :
    Rounded Λ o I e (H+B) (x+y) := by
  refine Blend.two a b (· + ·) ?_ ?_ ?_
  · intro i j k c
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul]
  · intro i j k c
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul]
  exact fun i p j q => ⟨Submodule.add_mem _ p.1 q.1,Λ.add_mem p.2.1 q.2.1,p.2.2.add q.2.2⟩

theorem Rounded.mul (w : Forms.ProductBound o r) (a : Rounded Λ o I e H x)
    (b : Rounded Λ o I e B y) : Rounded Λ o I e (norm s r H B) (x*y) := by
  refine Blend.two a b (· * ·) ?_ ?_ ?_
  · intro i j k c
    rw [add_mul,smul_mul_assoc,smul_mul_assoc]
  · intro i j k c
    rw [mul_add,mul_smul_comm,mul_smul_comm]
  exact fun i p j q => ⟨⟨I.mul_mem_left i q.1.1,p.1.2.mul q.1.2⟩,Λ.mul_mem p.2.1 q.2.1,
    mul_size w p.2.2 q.2.2⟩

theorem Rounded.neg (a : Rounded Λ o I e H x) : Rounded Λ o I e H (-x) := by
  apply Blend.map a (-LinearMap.id)
  intro y w
  exact ⟨Submodule.neg_mem _ w.1,Λ.neg_mem w.2.1,by
    intro i
    change |o.repr (-y) i| ≤ _
    rw [map_neg,Finsupp.neg_apply,abs_neg]
    exact w.2.2 i⟩

end WilliamsSSE.Paper.Corner
end
