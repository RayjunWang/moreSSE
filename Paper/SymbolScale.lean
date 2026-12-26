import Paper.SymbolInterchange

/-! # Moving diagonal factors through a shifted swap -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R : Type*} [CommRing R] {a b c f r s w : R}


theorem shift_swap (e : f*r=1) (x y : R) :
    diagonal f r * swap 0 1 (x*r) (y*f) = swap 0 1 (f*x) (r*y) * diagonal f r := by
  have t : f*(x*r)*f = f*x := by
    calc
      _ = f*x*(f*r) := by ring
      _ = _ := by rw [e,mul_one]
  have h : r*(-(y*f))*r = -(r*y) := by
    calc
      _ = -(r*y)*(f*r) := by ring
      _ = _ := by rw [e,mul_one]
  change diagonal f r * (U (x*r)*V (-(y*f))*U (x*r)) =
    U (f*x)*V (-(r*y))*U (f*x) * diagonal f r
  rw [← mul_assoc,← mul_assoc,shiftU e,t,mul_assoc (U _) (diagonal _ _) (V _),shiftV e,h,
    ← mul_assoc (U _) (V _) (diagonal _ _),mul_assoc _ (diagonal _ _) (U _),shiftU e,t]
  simp only [mul_assoc]

theorem shift_diag (e : f*r=1) (x y : R) :
    diagonal f r * (swap 0 1 (x*r) (y*f) * swap 0 1 (-r) (-f)) =
      diagonal (f*x) (r*y) := by
  have q := shift_swap e (-1) (-1)
  rw [neg_one_mul,neg_one_mul,mul_neg_one,mul_neg_one] at q
  rw [← mul_assoc,shift_swap e,mul_assoc,q,swap_neg,
    show diagonal f r = swap 0 1 f r * swap 0 1 (-1) (-1) from rfl,inv_mul_cancel_left]
  rfl

theorem twisted (h : (1-a*b)*r=1) (t : (1-a*c)*s=1) :
    U (-(a*r)) * V (c*(1-a*b)) =
      ds a c s * (V (c*s*(1-a*b)) *
        (swap 0 1 ((1-a*c)*r) (s*(1-a*b)) * swap 0 1 (-r) (-(1-a*b))) *
        U (-(a*s*r))) := by
  let F := MulAut.conj (normalizer a b r)⁻¹
  have u : F (ds a c s) = ds a c s := by
    unfold F
    rw [MulAut.conj_apply,← (central t _).eq,mul_inv_cancel_right]
  have e := congrArg F (interchange t)
  rw [map_mul,map_mul F (ds _ _ _),u,map_mul F (V _ * _),map_mul F (V _)] at e
  simpa only [F,U,V,up h,down h,conj_diag h,neg_mul] using e

end WilliamsSSE.Paper.Symbols
end
