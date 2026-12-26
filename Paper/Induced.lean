import Paper.Tracked

/-! # A column formula for one specified periodic transport -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Action Williams.Subdivision Williams.Rounding Williams.Rounding.Hub
open Matrix PowerSeries
variable {I J K L T W Y Λ Ψ : Type} {a b m n r N k d : ℕ}
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {F : Matrix T T ℕ}
  {C : Matrix I K ℕ} {D : Matrix J L ℕ} {G : Matrix T W ℕ}
  {U : Matrix L K S} {V : Matrix W L S}
  {p : I → Λ} {q : J → Λ} {t : T → Λ}

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype T] [Fintype W]
variable [DecidableEq J]
  {α : Fin m ≃ I} {β : Fin n ≃ J} {γ : Fin r ≃ T}
  {u : Periods.Moves (number B β) (number A α)} {v : Periods.Moves (number F γ) (number B β)}

def Induced (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    (C : Matrix I K ℕ) (D : Matrix J L ℕ) (U : Matrix L K S)
    (α : Fin m ≃ I) (β : Fin n ≃ J) (u : Periods.Moves (number B β) (number A α)) : Prop :=
  FiniteM U ∧ ∃ (a : ℕ) (P : Matrix J I ℕ), Actual B A β α a P u ∧
      Modulo B ((X : S)^a • constM (P*C)) (constM D*U)

omit [Fintype K] in
theorem Tracked.choose (h : Tracked N A B C D U p q) (α : Fin m ≃ I) (β : Fin n ≃ J) :
    ∃ u, Induced A B C D U α β u ∧ Observes N q p β α u := by
  obtain ⟨a,P,u,w,hc,x⟩ := h.2 α β
  exact ⟨u,⟨h.1,a,P,w,x⟩,hc⟩

omit [Fintype K] in
theorem Induced.join [DecidableEq T] (h : Induced A B C D U α β u)
    (g : Induced B F D G V β γ v) : Induced A F C G (V*U) α γ (Periods.thenMove v u) := by
  obtain ⟨h,d,P,w,x⟩ := h
  obtain ⟨g,l,Q,z,y⟩ := g
  refine ⟨g.mul h,l+d,Q*P,z.join w,?_⟩
  have a := (x.along z.word).shift l
  have u := y.right h
  rw [Matrix.mul_smul,smul_smul,← pow_add,← constM_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← constM_mul] at a
  rw [Matrix.smul_mul,Matrix.mul_assoc] at u
  exact a.trans u

theorem Induced.back [DecidableEq I] [DecidableEq L]
    (h : Induced A B C D U α β u) {H : Matrix K L S} (r : FiniteM H)
    (inv : U*H=1) : Induced B A D C H β α (inverse u) := by
  obtain ⟨_,d,P,w,x⟩ := h
  obtain ⟨a,Q,g,e⟩ := w.back
  refine ⟨r,a,A^d*Q,g,?_⟩
  have b := ((x.right r).along g.word).shift a
  rw [Matrix.mul_assoc,inv,Matrix.mul_one,← constM_mul (A^d*Q) D] at b
  apply b.symm.trans
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_add,add_comm a d,
    ← Matrix.mul_assoc,← constM_mul,Matrix.mul_assoc (A^d),← Matrix.mul_assoc Q,e,
    ← Matrix.mul_assoc,← pow_add,constM_mul,Matrix.mul_assoc]
  exact (Modulo.time A ((finite_const C).mul r) _).symm


end WilliamsSSE.Paper.Decoration
end
