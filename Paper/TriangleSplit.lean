import Paper.TriangleCommon

/-! # Splitting two ordered diagonal factors with a spare index -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem spare (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (y : Rˣ) :
    tor i j y⁻¹ * tor i k y=tor j k y := by
  have a : tor j k y * swap i j 1 1 = swap i j (↑y⁻¹) (y:R) * tor j k y := by
    have t := torus_shift jk ij (vr y) 1
    have s := torus_shift jk ij.symm (vr y) (-1)
    simp [weight,ij,ik] at t s
    change H j k _ _ * _ = _ * H j k _ _
    rw [swap,swap,← mul_assoc,← mul_assoc,t,mul_assoc _ (H _ _ _ _),s]
    simp only [assoc,t]
  have w : swap i j 1 1 * tor j k y = tor i k y * swap i j 1 1 := by
    rw [tor,tor,H,H,← assoc,swap_push ij ik jk,assoc,swap_push ij ik jk,← assoc]
  apply mul_right_cancel (b:=swap i j 1 1)
  rw [assoc,← w,a,← assoc,show tor i j y⁻¹ = H i j (↑y⁻¹) (↑y⁻¹⁻¹) from rfl,H,inv_inv,swap_neg i j (1:R) 1,
    assoc,assoc,inv_mul_cancel_left]

theorem split (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x y : Rˣ) :
    tor i j y⁻¹ * tor i k (x*y) = tor i k x * tor j k y := by
  rw [mul_comm x y,← inv_mul_eq_iff_eq_mul.mpr (multiply ik y x),
    ← assoc,((central y x _).inv_left).symm.eq,assoc,← assoc (tor _ _ _),
    spare ij ik jk,swap_last ij.symm jk ik,inv_mul_cancel_left]

end WilliamsSSE.Paper.TriangleSymbol
end
