import Paper.TriangleBilinear

/-! # Opposite parameters in a unit symbol -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem negative (u : Rˣ) : brace u (-u) = 1 := by
  have e : tor 0 1 u * tor 0 1 (-u)⁻¹=tor 0 1 (-1) := by
    rw [tor,tor,tor,H,H,H,inv_inv,assoc,← assoc (swap 0 1 (-1:R) (-1)),
      rot_minus n01 (show (↑(-u)⁻¹:R) * ↑(-u)=1 by rw [mul_comm,vr])]
    simp only [Units.val_neg, Units.val_one, inv_neg, inv_one, swap_neg]
    group
  rw [multiply n01] at e
  have t : u*(-u)⁻¹= -1 := by simp
  rw [t,right_inv] at e
  exact inv_eq_one.mp (mul_right_cancel (e.trans (one_mul _).symm))

end WilliamsSSE.Paper.TriangleSymbol
end
