import Paper.Symbols

/-! # The Dennis–Stein factor in an interchange of opposite roots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R : Type*} [CommRing R] {a b c f r s w : R}

abbrev U (x : R) := root 0 1 x
abbrev V (x : R) := root 1 0 x
theorem ne : (0:ℕ) ≠ 1 := by decide

theorem ds_project (e : (1-a*b)*r=1) : project (ds a b r) = 1 := by
  have h : (1-b*a)*r=1 := by rw [mul_comm b];exact e
  have t := pCompare h
  rwa [sign h,map_inv,inv_eq_one] at t

theorem central (e : (1-a*b)*r=1) (z : St R) : Commute (ds a b r) z :=
  kernel_central (ds_project e) _

theorem interchange (e : (1-a*b)*r=1) :
    U (-a) * V b = ds a b r * (V (b*r) * diagonal (1-a*b) r * U (-(a*r))) := by
  rw [← mul_assoc,← mul_assoc,(central e _).eq]
  simp only [ds,U,V,rneg ne.symm (b*r),rneg ne (a*r)]
  group

theorem conj_diag (e : (1-a*b)*r=1) (x y : R) :
    MulAut.conj (normalizer a b r)⁻¹ (diagonal x y) =
      swap 0 1 (x*r) (y*(1-a*b)) * swap 0 1 (-r) (-(1-a*b)) := by
  simp only [diagonal,swap,map_mul,up e,down e,neg_mul,one_mul]

theorem shiftU (e : f*r=1) (x : R) :
    diagonal f r * U x = U (f*x*f) * diagonal f r := by
  rw [diagonal,U,mul_assoc,swap_upper ne minus_sq,neg_neg,one_mul,mul_neg_one,
    ← mul_assoc,swap_lower ne e,mul_neg,mul_neg,neg_mul,neg_neg,mul_assoc]

theorem shiftV (e : f*r=1) (x : R) :
    diagonal f r * V x = V (r*x*r) * diagonal f r := by
  rw [diagonal,V,mul_assoc,swap_lower ne minus_sq,neg_neg,mul_one,neg_one_mul,
    ← mul_assoc,swap_upper ne e,neg_mul_neg,mul_assoc]

end WilliamsSSE.Paper.Symbols
end
