import Paper.FrameChoice
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The integral linear system for all module maps -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}

def slot (r : ℕ) : (Fin r × Fin r) ≃ Fin (r*r) := finProdFinEquiv
def row (s r : ℕ) : Fin s × Fin r × Fin r ≃ Fin (s*(r*r)) :=
  (Equiv.prodCongr (Equiv.refl _) (slot r)).trans finProdFinEquiv

def unpack (r : ℕ) (x : Fin (r*r) → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => x (slot r (i,j))

def packMatrix (M : Matrix (Fin r) (Fin r) R) (i : Fin (r*r)) : R :=
  M ((slot r).symm i).1 ((slot r).symm i).2

omit [CommRing R] in
theorem unpack_pack (M : Matrix (Fin r) (Fin r) R) : unpack r (packMatrix M) = M := by
  ext i j
  simp [unpack,packMatrix]

def system (A B : Fin s → Matrix (Fin r) (Fin r) R) :
    Matrix (Fin (s*(r*r))) (Fin (r*r)) R := Matrix.of fun i j =>
  let u := (row s r).symm i
  let v := (slot r).symm j
  (if v.2=u.2.2 then A u.1 u.2.1 v.1 else 0) -
    (if v.1=u.2.1 then B u.1 v.2 u.2.2 else 0)

theorem at_entry (A B : Fin s → Matrix (Fin r) (Fin r) R)
    (x : Fin (r*r) → R) (i : Fin s) (j k : Fin r) :
    (system A B *ᵥ x) (row s r (i,j,k)) =
    (A i * unpack r x) j k - (unpack r x * B i) j k := by
  rw [Matrix.mulVec,dotProduct,← Equiv.sum_comp (slot r),Fintype.sum_prod_type]
  simp only [system,of_apply,Equiv.symm_apply_apply,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib]
  simp [Matrix.mul_apply,unpack,mul_comm]

theorem solutions (A B : Fin s → Matrix (Fin r) (Fin r) R) (x : Fin (r*r) → R) :
    system A B *ᵥ x=0 ↔ ∀ i, A i * unpack r x = unpack r x * B i := by
  constructor
  · intro h i
    ext j k
    exact sub_eq_zero.mp ((at_entry A B x i j k).symm.trans (congrFun h _))
  intro h
  ext i
  obtain ⟨⟨l,j,k⟩,rfl⟩ := (row s r).surjective i
  rw [at_entry,h,sub_self,Pi.zero_apply]

theorem system_bound {A B : Fin s → Z r r} (u : ∀ i, Small t (A i)) (v : ∀ i, Small t (B i)) :
    Small (t+1) (system A B) := by
  intro i j
  rw [system,of_apply,pow_succ,mul_two]
  apply (Int.natAbs_sub_le ..).trans
  apply Nat.add_le_add
  · split
    · exact u _ _ _
    simp
  split
  · exact v _ _ _
  simp

theorem system_lift (A B : Fin s → Z r r) :
    lift (system A B) = system (fun i => lift (A i)) (fun i => lift (B i)) := by
  ext i j
  simp only [lift_apply,system,Matrix.of_apply,Int.cast_sub]
  split_ifs <;> simp

def asMatrix (r : ℕ) : (Fin (r*r) → ℚ) →ₗ[ℚ] Mat r where
  toFun := unpack r
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem lift_det (Y : Z n n) : (lift Y).det = (Y.det:ℚ) :=
  (RingHom.map_det (Int.castRingHom ℚ) Y).symm

end WilliamsSSE.Paper.Frames
end
