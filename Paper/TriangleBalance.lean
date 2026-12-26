import Paper.TriangleSplit

/-! # The central correction contributed by interchanging the diagonal factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem balance (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a d u : Rˣ) :
    tor i j u⁻¹ * (tor i k (a*u)*tor j k d) =
      brace u d * (brace a (u*d) * (tor j k (u*d) * tor i k a)) := by
  rw [← assoc,split ij ik jk,assoc,multiply jk u d,
    exchange (central u d _).symm.eq,swap_last ij ik jk]

theorem unit_second (u d : Rˣ) (x : R) (e : 1-x*d=↑u⁻¹) :
    ds x (d:R) (u:R)=brace u⁻¹ d := by
  have t : (1-x*d)*(u:R)=1 := by rw [e,mul_comm,vr]
  have g : (1-↑u⁻¹)*↑d⁻¹=x := by rw [← e,sub_sub_cancel,mul_assoc,vr,mul_one]
  rw [Symbols.skew t,skew,brace,g,inv_inv]

theorem split_price (u d : Rˣ) (x y : R)
    (e : 1-x*((d:R)*y)=↑u⁻¹) :
    ds x ((d:R)*y) (u:R)=ds (x*d) y (u:R)*(brace u d)⁻¹ := by
  have g : (1-x*((d:R)*y))*(u:R)=1 := by rw [e,mul_comm,vr]
  have t : 1-y*x*d=↑u⁻¹ := by rw [← e];ring
  rw [product g,unit_second u d _ t,left_inv]

end WilliamsSSE.Paper.TriangleSymbol
end
