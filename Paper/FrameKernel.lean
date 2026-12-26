import Paper.FrameGrid

/-! # A small integral scaled projection onto the intertwining equations' kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}

def lift (Y : Z m n) : Matrix (Fin m) (Fin n) ℚ := Y.map (Int.castRingHom ℚ)

theorem lift_apply (Y : Z m n) (i j) : lift Y i j = (Y i j : ℚ) := rfl

theorem lift_mul (Y : Z m n) (W : Z n r) : lift (Y*W) = lift Y * lift W := by
  ext i j
  simp [lift_apply,Matrix.mul_apply]

theorem lift_smul (d : ℤ) (Y : Z m n) : lift (d • Y) = (d:ℚ) • lift Y := by
  ext i j
  simp [lift_apply,Matrix.smul_apply]

theorem lift_sub (Y W : Z m n) : lift (Y-W) = lift Y-lift W := by
  ext i j
  simp [lift_apply]

theorem lift_one (n : ℕ) : lift (1 : Z n n) = 1 := by
  ext i j
  simp [lift_apply,Matrix.one_apply]

def project (Y : Z m n) (W : Z n m) (δ : ℤ) := δ • (1 : Z n n) - W*Y

def kernelBits (m t : ℕ) := m+(inverseBits m t+t)+1

theorem project_size {W : Z n m} (a : Small t Y) (b : Small (inverseBits m t) W)
    (c : δ.natAbs ≤ 2^((m+t)*m)) :
    Small (kernelBits m t) (project Y W δ) := by
  intro i j
  have e := b.mul a i j
  have f : δ.natAbs ≤ 2^(m+(inverseBits m t+t)) :=
    c.trans (Nat.pow_le_pow_right (by decide) (by unfold inverseBits;omega))
  have k : (δ • (1 : Z n n) i j).natAbs ≤ δ.natAbs := by
    rw [smul_eq_mul,Matrix.one_apply]
    split <;> simp
  rw [project,Matrix.sub_apply,Matrix.smul_apply]
  exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (k.trans f) e).trans (by
    rw [kernelBits,pow_succ];omega))

theorem project_kernel (a : Small t Y) :
    ∃ (K : Z n n) (δ : ℤ), δ ≠ 0 ∧ Small (kernelBits m t) K ∧ Y*K=0 ∧
      ∀ x, lift Y *ᵥ x=0 → lift K *ᵥ x = (δ:ℚ) • x := by
  obtain ⟨W,d,l,w,b,c⟩ := small_inverse a
  refine ⟨_,d,l,project_size a b c,?_,?_⟩
  · rw [project,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,← Matrix.mul_assoc,w,sub_self]
  intro x h
  rw [project,lift_sub,lift_smul,lift_one,lift_mul,sub_mulVec,smul_mulVec,one_mulVec,
    ← mulVec_mulVec,h,mulVec_zero,sub_zero]

end WilliamsSSE.Paper.Frames
end
