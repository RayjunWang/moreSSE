import Paper.TriangleBrace

/-! # Bilinearity and inversion of torus commutators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem right_mul (u v w : Rˣ) : brace u (v*w)=brace u v*brace u w := by
  have a (v : Rˣ) : (1-(u:R)*((1-(v:R))*↑u⁻¹))*↑v⁻¹=1 := by rw [to_factor,vr]
  have b := Symbols.second (a v) (a w)
  have e : Symbols.plus (u:R) ((1-(v:R))*↑u⁻¹) ((1-(w:R))*↑u⁻¹) =
      (1-↑(v*w))*↑u⁻¹ := by
    rw [Symbols.plus,to_factor,Units.val_mul]
    ring
  rw [e,← Units.val_mul,← mul_inv] at b
  exact b

theorem left_mul (u v w : Rˣ) : brace (u*v) w=brace u w*brace v w := by
  rw [mul_comm u v,skew (v*u),right_mul,mul_inv_rev,← skew u w,← skew v w]

theorem left_inv (u v : Rˣ) : brace u⁻¹ v=(brace u v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← left_mul,inv_mul_cancel,one_brace]

theorem right_inv (u v : Rˣ) : brace u v⁻¹=(brace u v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← right_mul,inv_mul_cancel,brace_one]

theorem same_index (ij : i ≠ j) (u v : Rˣ) :
    bracket (tor i j u) (tor i j v)=brace u v^2 := by
  apply bracket_eq
  rw [multiply ij u v,multiply ij v u,skew v u,mul_comm v u,pow_two]
  group

end WilliamsSSE.Paper.TriangleSymbol
end
