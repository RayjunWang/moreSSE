import Paper.JointProduct

/-! # Permutations on arbitrary finite classifier coordinates -/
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

variable {X X' Y' : Matrix I I ℕ}

theorem pre_one (A : Matrix I I ℕ) (x : Mark A) : Same (pre (id_lag A) x) x := by
  suffices h : Realizes x.B x.B (x.V * (1 : Matrix I I ℕ) * x.U) from h
  rw [Matrix.mul_one]
  exact Same.self x

theorem pre_mul (p : Lag A B H V n) (q : Lag B C R S m) (x : Mark C) :
    Same (pre p (pre q x)) (pre (compose p q) x) := by
  change Realizes x.B x.B (x.V * S * V * (H * R * x.U))
  rw [Matrix.mul_assoc x.V]
  exact Same.self (pre (compose p q) x)

namespace Classifier

variable (c : Classifier A E)

def advance (s : Lag A A P X n) (i : E) : E :=
  c.pay (pre s (c.onto i).choose)

theorem advance_apply (s : Lag A A P X n) (x : Mark A) :
    c.advance s (c.pay x) = c.pay (pre s x) :=
  (c.test _ _).mp ((same_pre s _ x).mpr ((c.test _ _).mpr (c.onto (c.pay x)).choose_spec))

theorem advance_back (s : Lag A A P X n) :
    Function.LeftInverse (c.advance s.flip) (c.advance s) := by
  intro i
  obtain ⟨x,rfl⟩ := c.onto i
  rw [advance_apply,advance_apply]
  exact (c.test _ _).mp (pre_back s.flip x)

def permutation (s : Lag A A P X n) : Equiv.Perm E :=
  ⟨c.advance s,c.advance s.flip,c.advance_back s,c.advance_back s.flip⟩

theorem permutation_apply (s : Lag A A P X n) (x : Mark A) :
    c.permutation s (c.pay x) = c.pay (pre s x) :=
  c.advance_apply s x

def actionGroup : Subgroup (Equiv.Perm E) where
  carrier := {f | ∃ (P X : Matrix I I ℕ) (n : ℕ) (s : Lag A A P X n),
    ∀ x : Mark A, f (c.pay x) = c.pay (pre s x)}
  one_mem' := ⟨_,_,_,id_lag A,fun x => (c.test _ _).mp (pre_one A x).symm⟩
  mul_mem' := by
    rintro f g ⟨P,X,n,s,r⟩ ⟨Q,Y,m,t,h⟩
    refine ⟨_,_,_,compose s t,fun x => ?_⟩
    change f (g (c.pay x)) = _
    rw [h,r]
    exact (c.test _ _).mp (pre_mul s t x)
  inv_mem' := by
    rintro f ⟨P,X,n,s,r⟩
    refine ⟨_,_,_,s.flip,fun x => ?_⟩
    apply f.injective
    change f (f.symm _) = _
    rw [f.apply_symm_apply,r]
    exact (c.test _ _).mp (pre_back s x).symm

theorem permutation_mem (s : Lag A A P X n) : c.permutation s ∈ c.actionGroup :=
  ⟨_,_,_,s,c.permutation_apply s⟩

end Classifier

end WilliamsSSE.Paper.Joint
end
