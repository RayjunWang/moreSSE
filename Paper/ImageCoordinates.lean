import Paper.ImageBasis

/-! # Computing in an independent column frame by a scaled inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

def coordBits (m t b : ℕ) := m+(Pivot.inverseBits m t+b)

theorem cancel {I : Type} {U V : Matrix (Fin k) I ℤ}
    (q : Function.Injective C.mulVec) (e : C*U=C*V) : U=V := by
  ext i j
  have p : C *ᵥ U.col j = C *ᵥ V.col j := congrArg (fun T => T.col j) e
  exact congrFun (q p) i

theorem scaled (q : Function.Injective C.mulVec) (c : Small t C) :
    ∃ W : Z k m, ∃ δ : ℤ, δ ≠ 0 ∧ W*C=δ • (1 : Z k k) ∧ Small (Pivot.inverseBits m t) W := by
  obtain ⟨W,δ,d,h,v,_⟩ := Pivot.small_inverse c
  refine ⟨W,δ,d,cancel q ?_,v⟩
  rw [← Matrix.mul_assoc,h,Matrix.mul_smul,Matrix.mul_one]

theorem coordinate {X : Z k n} {B : Z m n} (q : Function.Injective C.mulVec)
    (c : Small t C) (s : Small b B) (e : C*X=B) : Small (coordBits m t b) X := by
  obtain ⟨W,δ,p,h,v⟩ := scaled q c
  have g := v.mul s
  rw [← e,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.one_mul] at g
  intro i j
  have u := g i j
  rw [Matrix.smul_apply,smul_eq_mul,Int.natAbs_mul] at u
  exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr p)).trans u

theorem coordinate_value {X : Z k n} {B : Z m n} {W : Z k m} {δ : ℤ}
    (p : δ ≠ 0) (h : W*C=δ • (1 : Z k k)) (e : C*X=B) :
    X = Williams.PositiveDelay.divideBy (W*B) δ := by
  ext i j
  rw [← e,← Matrix.mul_assoc,h,Matrix.smul_mul,Matrix.one_mul]
  simp [Williams.PositiveDelay.divideBy,p]

end WilliamsSSE.Paper.ImageBasis
end
