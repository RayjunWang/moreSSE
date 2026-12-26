import Paper.SymbolScale

/-! # Addition of the second Dennis–Stein parameter -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R : Type*} [CommRing R] {a b c f r s w : R}


theorem rescaled (h : (1-a*b)*r=1) (t : (1-a*c)*s=1) :
    diagonal (1-a*b) r * (U (-(a*r)) * V (c*(1-a*b))) =
      ds a c s * (V (c*s*r) * diagonal ((1-a*b)*(1-a*c)) (r*s) * U (-(a*(r*s)))) := by
  have q : r*(c*s*(1-a*b))*r = c*s*r := by
    calc
      _ = (1-a*b)*r*(c*s*r) := by ring
      _ = _ := by rw [h,one_mul]
  rw [twisted h t,← mul_assoc,← (central t _).eq,mul_assoc,← mul_assoc _ (V _ * _),
    ← mul_assoc _ (V _),shiftV h,q,mul_assoc (V _),shift_diag h]
  rw [show a*s*r=a*(r*s) by ring]

def plus (a b c : R) := b+c*(1-a*b)

theorem plus_mul (a b c : R) : 1-a*plus a b c = (1-a*b)*(1-a*c) := by
  unfold plus
  ring

theorem plus_inv (h : (1-a*b)*r=1) (t : (1-a*c)*s=1) :
    (1-a*plus a b c)*(r*s)=1 := by
  rw [plus_mul,mul_mul_mul_comm,h,t,one_mul]

theorem second (h : (1-a*b)*r=1) (t : (1-a*c)*s=1) :
    ds a (plus a b c) (r*s) = ds a b r * ds a c s := by
  have w : b*r+c*s*r = plus a b c*(r*s) := by
    calc
      _ = b*r*((1-a*c)*s)+c*s*r := by rw [t,mul_one]
      _ = _ := by unfold plus; ring
  apply mul_right_cancel (b:=V (plus a b c*(r*s)) * diagonal (1-a*plus a b c) (r*s)
    * U (-(a*(r*s))))
  rw [← interchange (plus_inv h t),show V (plus a b c)=V b * V (c*(1-a*b)) from
    radd ne.symm _ _,← mul_assoc,interchange h,mul_assoc (ds _ _ _),
    mul_assoc (V _ * _),mul_assoc (V _),rescaled h t,← mul_assoc (V _) (ds _ _ _),
    ← (central t _).eq,plus_mul,← w]
  rw [show V (b*r+c*s*r) = V (b*r) * V (c*s*r) from radd ne.symm _ _]
  simp only [mul_assoc]

end WilliamsSSE.Paper.Symbols
end
