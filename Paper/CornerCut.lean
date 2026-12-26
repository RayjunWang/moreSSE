import Paper.CornerProduct

/-! # Projecting the bounded spanning products into the corner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}

def partOf (I : Ideal E) (e : E) : Submodule ℚ E where
  carrier := {x | x ∈ I ∧ Arrow e e x}
  zero_mem' := ⟨I.zero_mem,mul_zero _,zero_mul _⟩
  add_mem' := fun p q => ⟨I.add_mem p.1 q.1,p.2.add q.2⟩
  smul_mem' := fun q x p => ⟨by rw [Algebra.smul_def];exact I.mul_mem_left _ p.1,
    by rw [mul_smul_comm,p.2.src],by rw [smul_mul_assoc,p.2.dst]⟩

def projected (s r B H : ℕ) := norm s r (norm s r B H) B

theorem Cover.project [I.IsTwoSided] (a : Forms.ProductBound o r) (p : Cover Λ o H I)
    (u : e*e=e) (v : e ∈ Λ) (b : limited o B e) :
    partOf I e ≤ Submodule.span ℚ (subset Λ o (projected s r B H) (partOf I e)) := by
  let A := subset Λ o (projected s r B H) (partOf I e)
  let c := (LinearMap.mulRight ℚ e).comp (LinearMap.mulLeft ℚ e)
  have l : Submodule.span ℚ {x | x ∈ I ∧ x ∈ Λ ∧ limited o H x} ≤
      (Submodule.span ℚ A).comap c := by
    apply Submodule.span_le.mpr
    rintro x ⟨w,i,f⟩
    have t : e*x*e ∈ I := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left I _ w)
    have j : Arrow e e (e*x*e) := ⟨by rw [← mul_assoc,← mul_assoc,u],by rw [mul_assoc,u]⟩
    exact Submodule.subset_span (s:=A) ⟨⟨t,j⟩,Λ.mul_mem (Λ.mul_mem v i) v,
      mul_size a (mul_size a b f) b⟩
  rintro x ⟨t,j⟩
  have y : e*x*e ∈ Submodule.span ℚ A := l (p _ t)
  rw [j.src,j.dst] at y
  exact y

end WilliamsSSE.Paper.Corner
end
