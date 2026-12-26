import Paper.SecondOrder

/-! # An elementary expression for a level-two Dennis–Stein symbol -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}

def linear (z : RingAt 2) : ℤ →+ Bit where
  toFun a := read (digit h2 (eps*a) z)
  map_zero' := by rw [Int.cast_zero,mul_zero,digit_zero,map_zero]
  map_add' a b := by
    rw [← map_add,← digit_plus (eps_perm z a) (eps_perm z b)]
    have y : eps*b*(z*(eps*a))=0 := by
      rw [show eps*b*(z*(eps*a))=eps*eps*(a*b*z) by ring,eps_sq,zero_mul]
    rw [plus,Int.cast_add,mul_add,mul_sub,y,sub_zero,mul_one]

theorem scale (z : RingAt 2) (a : ℤ) :
    read (digit h2 (eps*a) z)=(a:Bit)*read (digit h2 eps z) := by
  have t := map_zsmul (linear z) a (1:ℤ)
  rw [zsmul_eq_mul,mul_one,zsmul_eq_mul] at t
  change _ = (a:Bit)*read (digit h2 (eps*↑(1:ℤ)) z) at t
  rw [Int.cast_one,mul_one] at t
  exact t

def phi (x : RingAt 2) := read (digit h2 x eps)

theorem phi_plus (x y : RingAt 2) : phi (plus eps x y)=phi x+phi y := by
  unfold phi
  rw [digit_plus (tau_good _ _) (tau_good _ _),map_add]

theorem phi_shift (x : RingAt 2) (a : ℤ) :
    phi (x+eps*a) = phi x+(a:Bit) := by
  have t := phi_plus x (eps*a)
  rw [plus,mul_sub,show eps*a*(eps*x)=0 from by
    rw [show eps*a*(eps*x)=eps*eps*(a*x) by ring,eps_sq,zero_mul],
    sub_zero,mul_one] at t
  rw [t,phi,phi,scale,unit_digit,mul_one]

theorem phi_step (a : ℤ) : phi (↑(a+1:ℤ))=phi (a:RingAt 2)+(a:Bit) := by
  have t := phi_plus (a:RingAt 2) 1
  rw [show plus eps (a:RingAt 2) 1=↑(a+1:ℤ)+eps*(-↑a) from by
        rw [plus,Int.cast_add,Int.cast_one];ring,← Int.cast_neg,phi_shift,
      show phi 1=0 by rw [phi,one_digit,map_zero],add_zero,Int.cast_neg] at t
  exact eq_add_of_add_neg_eq t

end WilliamsSSE.Paper.Second
end
