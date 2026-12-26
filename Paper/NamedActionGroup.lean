import Paper.NamedCharge

/-! # The additive group of actual ordered stationary characters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}

theorem neutral (A : Mat m m) (N : ℕ) :
    VectorOf N (LinearMap.id : D A →ₗ[ℤ] D A) 0 := by
  refine ⟨ints (A^0),0,0,Models.id A 0,?_,by simp⟩
  rw [ints_pow,pow_zero]
  exact .nil _

theorem Occurs.add (p : Occurs A B N u) (t : Occurs B D₁ N v) :
    Occurs A D₁ N (u+v) := by
  obtain ⟨e,h,r⟩ := p
  obtain ⟨f,g,l⟩ := t
  exact ⟨f.trans e,h.join g,vector_add r l⟩

theorem Occurs.neg (p : Occurs A B N u) : Occurs B A N (-u) := by
  obtain ⟨e,h,r⟩ := p
  have g := vector_spec N (e:=e.symm) h.inv.1
  have t := vector_add r g
  have y : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext x
    exact e.apply_symm_apply _
  rw [y] at t
  have l := vector_unique t (neutral A N)
  exact ⟨e.symm,h.inv,(eq_neg_of_add_eq_zero_right l) ▸ g⟩

def imageGroup (A : Mat m m) (N : ℕ) : AddSubgroup (SG.Vector N) where
  carrier := {v | Occurs A A N v}
  zero_mem' := ⟨LinearEquiv.refl _ _,⟨fun _ => rfl,fun _ => Iff.rfl⟩,neutral A N⟩
  add_mem' := fun h g => Occurs.add h g
  neg_mem' := fun h => Occurs.neg h

theorem clock_mem (A : Mat m m) (N : ℕ) : timeValue A N ∈ imageGroup A N := by
  let w : Rep A A := ⟨A,1,1,0,by constructor <;> simp⟩
  refine ⟨equiv (action w),ordered_equiv _,?_⟩
  have q : Models (equiv (action w)).toLinearMap A 0 := w.models
  simpa using represented q (time_step A N)

theorem bill_mem (p : Lag A B U V k) (t : SG.WordCost N A B U v) : Occurs A B N v := by
  obtain ⟨j,o⟩ := occurs_of_lag p t
  have h := (imageGroup A N).nsmul_mem (clock_mem A N) j
  simpa using Occurs.add h o

end WilliamsSSE.Paper.Named
end
