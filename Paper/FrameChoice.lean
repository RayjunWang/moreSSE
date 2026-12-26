import Paper.FrameKernel

/-! # Explicitly small integral solutions on the nonsingular locus -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}

def castVec (x : Fin n → ℤ) (i : Fin n) : ℚ := x i

theorem lift_vec (X : Z m n) (x : Fin n → ℤ) :
    lift X *ᵥ castVec x = castVec (X *ᵥ x) := by
  ext i
  simp [Matrix.mulVec,dotProduct,castVec,lift_apply]

theorem eval_bound (a : Small t K) (l : Fin n → Fin (r+1)) (i : Fin n) :
    ((K *ᵥ fun j => ((l j).val:ℤ)) i).natAbs ≤ 2^(n+(t+r)) := by
  rw [Matrix.mulVec,dotProduct]
  apply many
  intro j
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul (a i j) ((Nat.lt_succ_iff.mp (l j).isLt).trans r.lt_two_pow_self.le)

def choiceBits (m n r t : ℕ) := n+(kernelBits m t+r)

theorem integral_point (F : (Fin n → ℚ) →ₗ[ℚ] Mat r)
    (a : Small t Y) (x : Fin n → ℚ) (e : lift Y *ᵥ x=0) (d : (F x).det ≠ 0) :
    ∃ z : Fin n → ℤ, Y *ᵥ z=0 ∧ (F (castVec z)).det ≠ 0 ∧
      ∀ i, (z i).natAbs ≤ 2^choiceBits m n r t := by
  obtain ⟨K,g,h,b,p,q⟩ := project_kernel a
  let D := F.comp (lift K).mulVecLin
  have v : (D x).det ≠ 0 := by
    change (F (lift K *ᵥ x)).det ≠ 0
    rw [q x e,map_smul,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h)) d
  obtain ⟨z,w⟩ := grid D x v
  let l (j : Fin n) := ((z j).val:ℤ)
  refine ⟨K *ᵥ l,?_,?_,eval_bound b z⟩
  · rw [mulVec_mulVec,p,zero_mulVec]
  rw [← lift_vec]
  change (F (lift K *ᵥ (fun i => ((z i).val:ℚ)))).det ≠ 0 at w
  rw [show castVec l = (fun i => ((z i).val:ℚ)) by ext i; simp [castVec,l]]
  exact w

end WilliamsSSE.Paper.Frames
end
