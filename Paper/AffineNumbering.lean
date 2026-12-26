import Paper.AffineLinear

/-! # Recovering the affine form of a group given only in numbered coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {P Q : Matrix I I ℕ} {c : Labels A} {x y z w : Mark A}
variable {G E : Type}

def identify (a : Classifier A E) (b : Classifier A G) : E ≃ G where
  toFun i := b.pay (a.onto i).choose
  invFun j := a.pay (b.onto j).choose
  left_inv i := by
    have t := (b.test _ _).mpr (b.onto (b.pay (a.onto i).choose)).choose_spec
    exact ((a.test _ _).mp t).trans (a.onto i).choose_spec
  right_inv j := by
    have t := (a.test _ _).mpr (a.onto (a.pay (b.onto j).choose)).choose_spec
    exact ((b.test _ _).mp t).trans (b.onto j).choose_spec

theorem identify_pay (a : Classifier A E) (b : Classifier A G) (x : Mark A) :
    identify a b (a.pay x) = b.pay x :=
  (b.test _ _).mp ((a.test _ _).mpr (a.onto (a.pay x)).choose_spec)

theorem conjugate (a : Classifier A E) (b : Classifier A G)
    {p : Equiv.Perm E} (h : p ∈ a.actionGroup) :
    ((identify a b).symm.trans (p.trans (identify a b))) ∈ b.actionGroup := by
  obtain ⟨U,V,k,s,t⟩ := h
  refine ⟨U,V,k,s,fun x => ?_⟩
  rw [Equiv.trans_apply,Equiv.trans_apply,← identify_pay a b x,Equiv.symm_apply_apply,t,identify_pay]

theorem affine_in_labels (a : Classifier A E) (r : Recurrent A)
    {p : Equiv.Perm E} (h : p ∈ a.actionGroup) :
    ∀ i j u v, identify a (canonical r).c i + identify a (canonical r).c j =
      identify a (canonical r).c u + identify a (canonical r).c v →
      identify a (canonical r).c (p i) + identify a (canonical r).c (p j) =
      identify a (canonical r).c (p u) + identify a (canonical r).c (p v) := by
  intro i j u v e
  have z := affine r (conjugate a (canonical r).c h)
  simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using
    (affine_iff _).mp z _ _ _ _ e

end WilliamsSSE.Paper.AffineLabels
end
