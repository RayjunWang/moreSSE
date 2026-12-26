import Paper.SecondLinear

/-! # The two coordinates of a linear polynomial give the entire parity -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}

theorem phi_constant (a : ℤ) : phi a=(chooseTwo a:Bit) := by
  induction a using Int.induction_on with
  | zero => simp [chooseTwo,phi,digit_zero]
  | succ n t => rw [phi_step,t,choose_step,Int.cast_add]
  | pred n t =>
    have p := phi_step (-↑n-1)
    have q := choose_step (-↑n-1)
    rw [sub_add_cancel] at p q
    rw [t,q,Int.cast_add] at p
    exact add_right_cancel p.symm

theorem formula (s x y : ℤ) :
    read (digit h2 (eps*s) (x+eps*y))=(s:Bit)*((chooseTwo x:Bit)+y) := by
  rw [scale,digit_skew (tau_good _ _).symm,map_neg,neg_bit]
  change (s:Bit)*phi (x+eps*y)=_
  rw [phi_shift,phi_constant]

theorem flipped (s x y : ℤ) :
    read (digit h2 (x+eps*y) (eps*s))=(s:Bit)*((chooseTwo x:Bit)+y) := by
  rw [digit_skew (eps_perm _ _).symm,map_neg,neg_bit,formula]

theorem product (x y z w : ℤ) :
    ((x:RingAt 2)+eps*y)*(z+eps*w)=↑(x*z)+eps*↑(x*w+y*z) := by
  push_cast
  linear_combination (↑y*↑w)*eps_sq

theorem reciprocal_linear (a : ℤ) :
    recip (1-eps*(a:RingAt 2))=1+eps*(a:RingAt 2) := by
  simp [recip,geometric]

theorem eps_product (x y z : ℤ) :
    (eps*x)*(y+eps*z)=eps*↑(x*y) := by
  push_cast
  linear_combination (↑x*↑z)*eps_sq

end WilliamsSSE.Paper.Second
end
