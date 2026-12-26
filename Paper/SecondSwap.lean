import Paper.SecondDigit

/-! # Expansion at an arbitrary two by two interchange -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}

def localCharge (a c d r s : ℤ) :=
  a*d + s*c + s*r*d + s*chooseTwo r

theorem crossing_det (a c d r s : ℤ) :
    Scan.det (1-eps*(a:RingAt 2)) (-(eps*(s:RingAt 2))) (-(r:RingAt 2)-eps*(c:RingAt 2)) (1-eps*(d:RingAt 2)) =
      1-eps*((a+d+r*s:ℤ):RingAt 2) := by
  unfold Scan.det
  push_cast
  linear_combination (↑a*↑d-↑s*↑c)*eps_sq

theorem right_pivot (a w : ℤ) :
    (1-(1-eps*(w:RingAt 2))*recip (1-eps*(a:RingAt 2)))*recip (1-eps*(a:RingAt 2))=eps*((w-a:ℤ):RingAt 2) := by
  rw [reciprocal_linear]
  push_cast
  linear_combination (2*↑w*↑a-↑a^2+eps*↑w*↑a^2)*eps_sq

theorem other_entry (r c w : ℤ) :
    (-(r:RingAt 2)-eps*(c:RingAt 2))*recip (1-eps*(w:RingAt 2)) =
      ((-r:ℤ):RingAt 2)+eps*((-c-r*w:ℤ):RingAt 2) := by
  rw [reciprocal_linear]
  push_cast
  linear_combination -↑c*↑w*eps_sq

theorem bit_crossing (a c d r s u : Bit) :
    s*(u+r+(-c-r*(a+d+r*s)))+(a+d+r*s-a)*(0+ -a)=a*d+s*c+s*r*d+s*u := by
  revert a c d r s u
  decide

theorem crossing_eq (a c d r s : ℤ) :
    read (crossing h2 (1-eps*(a:RingAt 2)) (-(eps*(s:RingAt 2))) (-(r:RingAt 2)-eps*(c:RingAt 2)) (1-eps*(d:RingAt 2))) =
      (localCharge a c d r s:Bit) := by
  rw [crossing,map_add,crossing_det,neg_neg,other_entry,right_pivot,formula]
  have h : (1:RingAt 2)-eps*(a:RingAt 2)=↑(1:ℤ)+eps*↑(-a) := by push_cast;ring
  rw [h,flipped,choose_negative,show chooseTwo 1=0 by decide,localCharge]
  push_cast
  exact bit_crossing _ _ _ _ _ _

end WilliamsSSE.Paper.Second
end
