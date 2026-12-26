import Paper.FrameHeight

/-! # Small frames in the group of rational invertible matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}
variable {X Y' D : Fin s → Z r r} {P Q : Mat r} {u v : (Mat r)ˣ} {a b : ℕ}

def Acts (X Y : Fin s → Z r r) (u : (Mat r)ˣ) :=
  ∀ i, lift (X i) * (u:Mat r) = (u:Mat r) * lift (Y i)

theorem Acts.mul (p : Acts X Y' u) (q : Acts Y' D v) : Acts X D (u*v) := by
  intro i
  rw [Units.val_mul,← Matrix.mul_assoc,p,Matrix.mul_assoc,q,Matrix.mul_assoc]

theorem Acts.inv (p : Acts X Y' u) : Acts Y' X u⁻¹ := by
  intro i
  calc
    _ = (↑u⁻¹:Mat r) * ((u:Mat r) * lift (Y' i)) * (↑u⁻¹:Mat r) := by
      rw [← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
    _ = _ := by rw [← p,← Matrix.mul_assoc,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem present (P Q : Z r r) (d : ℤ) (hd : d ≠ 0) (l : P*Q=d • 1) (w : Q*P=d • 1) :
    ∃ v : (Mat r)ˣ, (v:Mat r) = lift P ∧ lift Q = (d:ℚ) • (↑v⁻¹:Mat r) := by
  have nz : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  let U := (d:ℚ)⁻¹ • lift Q
  have x : lift P * U = 1 := by
    unfold U
    rw [Matrix.mul_smul,← lift_mul,l,lift_smul,lift_one,inv_smul_smul₀ nz]
  have y : U * lift P = 1 := by
    unfold U
    rw [Matrix.smul_mul,← lift_mul,w,lift_smul,lift_one,inv_smul_smul₀ nz]
  exact ⟨⟨_,_,x,y⟩,rfl,(smul_inv_smul₀ nz _).symm⟩

def budget (s r t : ℕ) := matrixBits s r t+denominatorBits s r t

theorem exists_small (h : ∀ i, Small t (X i)) (g : ∀ i, Small t (Y' i))
    (p : Acts X Y' u) : ∃ v, Acts X Y' v ∧ Size (budget s r t) v := by
  have det : (u:Mat r).det ≠ 0 := by
    have eq := congrArg Matrix.det u.val_inv
    rw [Matrix.det_mul,Matrix.det_one] at eq
    exact left_ne_zero_of_mul_eq_one eq
  obtain ⟨F,W,c,l,hc,o,a,b,d,z⟩ := small_pair h g (u:Mat r) det p
  obtain ⟨v,e,j⟩ := present F W c hc o a
  refine ⟨v,fun i => ?_,?_,?_⟩
  · rw [e,← lift_mul,l,lift_mul]
  · rw [e]
    exact (integral_low b).mono (Nat.le_add_right ..)
  · exact (show Low (denominatorBits s r t) (↑v⁻¹:Mat r) from ⟨_,_,hc,d,z,j⟩).mono
      (Nat.le_add_left ..)

end WilliamsSSE.Paper.Frames
end
