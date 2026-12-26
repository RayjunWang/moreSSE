import Paper.SchurPair
import Paper.SchurRegular

/-! # Outside parameters are independent of the order inside a pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

theorem Legal.col (g : Legal h M p q) (i : ℕ) :
    L M p q i=(M i q*M p p-M i p*M p q)*recip (delta M p q) := by
  have w := second_coefficient (reciprocal g.first) (show delta M p q =
    M p p*M q q-M p q*M q p from rfl) (M i p) (M i q)
  rw [L,left,g.inverse,eliminate,left,← mul_assoc,w.1]

theorem Legal.row (g : Legal h M p q) (i : ℕ) :
    W M p q i=(M q i*M p p-M p i*M q p)*recip (delta M p q) := by
  have w := second_coefficient (reciprocal g.first) (show delta M p q =
    M p p*M q q-M q p*M p q by rw [delta,mul_comm (M q p)]) (M p i) (M q i)
  rw [W,right,g.inverse,eliminate,left,← mul_assoc,
    show M q p * recip (M p p) * M p i=M p i*recip (M p p)*M q p by ring,w.1]

theorem combine_coeff {a b c d r s t : R} (w : a*r=1) (e : s=a*d-b*c)
    (z : s*t=1) (x y : R) :
    x*r - (y*a-x*b)*t*(c*r)=(x*d-y*c)*t := by
  rw [← (second_coefficient w e x y).2,sub_mul (x*r*s),mul_assoc (x*r),z,mul_one,
    mul_right_comm (y*a-x*b) t]

theorem Legal.col_other (g : Legal h M p q) : LL M p q=L M q p := by
  funext i
  rw [LL,combine,g.col,g.symm.col,delta_symm _ q,left,left]
  exact combine_coeff (reciprocal g.first) rfl (reciprocal g.unit) _ _

theorem Legal.row_other (g : Legal h M p q) : WW M p q=W M q p := by
  funext i
  rw [WW,combine,g.row,g.symm.row,delta_symm _ q,right,right]
  exact combine_coeff (reciprocal g.first)
    (show delta M p q=M p p*M q q-M q p*M p q by rw [delta,mul_comm (M q p)])
    (reciprocal g.unit) _ _

theorem Legal.left_eq (g : Legal h M p q) (pn : p ∉ l) (qn : q ∉ l) :
    outerL M p q l=outerL M q p l := by
  rw [outerL,outerL,g.col_other,g.symm.col_other,((family _).cols pn qn _ _).eq]

theorem Legal.right_eq (g : Legal h M p q) (pn : p ∉ l) (qn : q ∉ l) :
    outerW M p q l=outerW M q p l := by
  rw [outerW,outerW,g.row_other,g.symm.row_other,(row_swap qn pn _ _).eq]

end WilliamsSSE.Paper.SchurLift
end
