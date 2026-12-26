import Paper.EulerColumns
import Paper.SymbolOne

/-! # The additive symbol after shifting down a single coefficient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}
open scoped Fin.CommRing Fin.NatCast
variable (h : 0 < m)

abbrev down (m : ℕ) := downgrade (Nat.le_succ m)
abbrev P (m : ℕ) := Part (1:A m)

theorem down_T : down m (T m)=tau m := downgrade_tau _

theorem down_ev (x : A m) : aug h (down m x)=ev m x :=
  DFunLike.congr_fun (aug_downgrade (Nat.le_succ m) h (Nat.succ_pos m)) x

def quotient (a : P m) := Classical.choose (show T m ∣ a.val from (aug_ideal _ _).mp a.clean)
theorem decompose (a : P m) : a.val=T m*quotient a :=
  Classical.choose_spec (show T m ∣ a.val from (aug_ideal _ _).mp a.clean)

def shift (a : P m) := down m (quotient a)
theorem shift_eq (a : P m) (t : a.val=T m*x) : shift a=down m x :=
  cancel_one ((decompose a).symm.trans t)

theorem shift_add (a b : P m) :
    shift (a+b)=plus (tau m) (shift a) (shift b) := by
  have t : (a+b).val=T m*plus (T m) (quotient a) (quotient b) := by
    rw [Part.val_add,decompose a,decompose b,plus,plus,one_mul,mul_add,mul_assoc]
  rw [shift_eq _ t,plus,plus,map_add,map_mul,map_sub,map_one,map_mul,down_T]
  rfl

def phi : P m →+ SG.Vector m where
  toFun a := digit h (shift a) (tau m)
  map_zero' := by
    rw [shift_eq _ (x:=0) (by simp),map_zero,digit_zero]
  map_add' a b := by
    rw [shift_add,digit_plus (tau_good h _) (tau_good h _)]

theorem phi_monomial (i : Fin m) (z : A m) (a : P m) (t : a.val=z*T m^(i.val+1)) :
    digit h (down m z) (tau m^(i.val+1)) = (i.val+1) • phi h a := by
  have g : a.val = T m*(z*T m^i.val) := by rw [t,pow_succ',mul_left_comm]
  change _ = _ • digit h (shift a) (tau m)
  rw [digit_power,shift_eq _ g,map_mul,map_pow,down_T]

theorem phi_basis (i : Fin m) :
    phi h (basis 1 i) = SG.rotation m (i.val+1) 1 := by
  have g : (basis (1:A m) i).val = T m*(T m^i.val) := (pow_succ' _ _)
  change digit h (shift _) (tau m)=_
  rw [shift_eq _ g,map_pow,down_T]
  by_cases w : 0 < i.val
  · exact Residues.basis h _ w
  rw [show i.val=0 by omega,pow_zero,Symbols.one_digit]
  ext k
  simp [SG.rotation,SG.transfer]

end WilliamsSSE.Paper.Euler
end
