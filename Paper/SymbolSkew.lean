import Paper.SymbolSum

/-! # Skew-symmetry and first-parameter addition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R : Type*} [CommRing R] {a b c f r s w : R}


def reflect (R : Type*) [CommRing R] : MulAut (St R) :=
  (MulAut.conj (swap 0 1 (-1) (-1))).trans
    (MulAut.conj (normalizer 1 (1+1) (-1))⁻¹)

theorem reflect_U (x : R) : reflect R (U x) = V x := by
  have t : MulAut.conj (swap 0 1 (-1:R) (-1)) (U x) = V (-x) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    simpa only [neg_neg,one_mul,mul_neg_one] using swap_upper ne minus_sq x
  have e : (1-1*(1+1))*(-1:R) = 1 := by ring
  rw [reflect,MulEquiv.trans_apply,t,V,down e]
  congr 1
  ring

theorem reflect_V (x : R) : reflect R (V x) = U x := by
  have t : MulAut.conj (swap 0 1 (-1:R) (-1)) (V x) = U (-x) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    simpa only [neg_neg,one_mul,neg_one_mul,mul_one] using swap_lower ne minus_sq x
  have e : (1-1*(1+1))*(-1:R) = 1 := by ring
  rw [reflect,MulEquiv.trans_apply,t,U,up e,neg_mul_neg,mul_one]

theorem reflect_swap (e : f*r=1) : reflect R (swap 0 1 f r) = (swap 0 1 r f)⁻¹ := by
  rw [swap_alt ne ((mul_comm r f).trans e)]
  change reflect R (U f * V (-r) * U f) = _
  rw [map_mul,map_mul,reflect_U,reflect_V,mul_inv_rev,mul_inv_rev,← rneg ne.symm,
    ← rneg ne,neg_neg,mul_assoc]

theorem reflect_diag (e : f*r=1) : reflect R (diagonal f r) = (diagonal f r)⁻¹ := by
  rw [diagonal,map_mul,reflect_swap e,reflect_swap minus_sq,mul_inv_rev,← mul_inv_rev,
    rot_minus ne ((mul_comm r f).trans e),mul_inv_rev]

theorem reflect_ds (e : (1-a*b)*r=1) : reflect R (ds a b r) = ds a b r := by
  have t (z : St R) : MulAut.conj z (ds a b r) = ds a b r := by
    rw [MulAut.conj_apply,← (central e z).eq,mul_inv_cancel_right]
  rw [reflect,MulEquiv.trans_apply,t,t]

theorem skew (e : (1-a*b)*r=1) : ds a b r = (ds b a r)⁻¹ := by
  have h : (1-b*a)*r=1 := by rwa [mul_comm b]
  have u := congrArg (reflect R) (interchange e)
  rw [map_mul,reflect_U,reflect_V,map_mul,reflect_ds e,map_mul,map_mul,reflect_V,
    reflect_diag e,reflect_U] at u
  have t := congrArg Inv.inv (interchange h)
  simp only [U,V,mul_inv_rev,← rneg ne,← rneg ne.symm,neg_neg,mul_comm b a] at t
  rw [((central h _).inv_left).symm.eq] at t
  apply mul_right_cancel (b:=U (b*r) * (diagonal (1-a*b) r)⁻¹ * V (-(a*r)))
  rw [← u]
  simpa only [U,V,mul_assoc] using t

theorem first (h : (1-a*b)*r=1) (t : (1-c*b)*s=1) :
    ds (plus b a c) b (r*s) = ds a b r * ds c b s := by
  have e : (1-b*a)*r=1 := by rwa [mul_comm b]
  have v : (1-b*c)*s=1 := by rwa [mul_comm b]
  have z : (1-plus b a c*b)*(r*s)=1 := by rw [mul_comm (plus _ _ _)];exact plus_inv e v
  rw [skew z,second e v,(central e _).eq,mul_inv_rev,skew h,skew t]

end WilliamsSSE.Paper.Symbols
end
