import Paper.PhaseStrict

/-! # The left Perron multiplier as a real-valued character -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Matrix Finset Williams.PositiveDelay WilliamsSSE.Filtered
open _root_.WilliamsSSE.Paper.Oscillation Perron
variable {J : Type} [Fintype J] [DecidableEq J] {k q n : ℕ}
  {B : Matrix J J ℕ} {U V : Matrix J J ℝ} {w a : J → ℝ} {r : ℝ} {j : J}

def multiplier (w : J → ℝ) (U : Matrix J J ℝ) := ∑ i, (w ᵥ* U) i

omit [DecidableEq J] in
theorem total (w : J → ℝ) (U : Matrix J J ℝ) (s : ℝ)
    (p : ∑ i, w i=1) (h : w ᵥ* U=s • w) : multiplier w U=s := by
  unfold multiplier
  simp only [h,Pi.smul_apply,smul_eq_mul,← mul_sum,p,mul_one]

omit [DecidableEq J] in
theorem minus (w : J → ℝ) (U V : Matrix J J ℝ) :
    multiplier w (U-V)=multiplier w U-multiplier w V := by
  simp [multiplier,Matrix.vecMul_sub,Finset.sum_sub_distrib]

omit [DecidableEq J] in
theorem scalar (t : Normal B r w a j) (p : ∀ i j, 0<B i j)
    (u : realM B*U=U*realM B) : w ᵥ* U=multiplier w U • w := by
  have ne : Nonempty J := ⟨j⟩
  have v (i j) : 0 < realM B i j := Nat.cast_pos.mpr (p i j)
  obtain ⟨c,l⟩ := simple v t.weight.pos t.weight.mul (transported t.weight.mul u)
  rw [total w U c t.weight.sum l,l]

omit [DecidableEq J] in
theorem times (t : Normal B r w a j) (p : ∀ i j, 0<B i j)
    (u : realM B*U=U*realM B) (v : realM B*V=V*realM B) :
    multiplier w (U*V)=multiplier w U*multiplier w V := by
  apply total _ _ _ t.weight.sum
  rw [← vecMul_vecMul,scalar t p u,smul_vecMul,scalar t p v,smul_smul]

theorem fixed (t : Normal B r w a j) (u : (realM B)^k*U=(realM B)^k) :
    multiplier w U=1 := by
  have h := congrArg (fun V => w ᵥ* V) u
  rw [← vecMul_vecMul,power_left t.weight.mul,smul_vecMul] at h
  have z : r^k ≠ 0 := (pow_pos (zero_lt_one.trans_le t.weight.rate) k).ne'
  have c : w ᵥ* U=w := smul_right_injective _ z h
  exact total _ _ _ t.weight.sum (by rw [one_smul,c])

end WilliamsSSE.Paper.PhaseColor
end
