import Paper.TransportDelta

/-! # The level-two character and its arithmetic -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}

abbrev eps := tau 2
abbrev h2 : 0 < (2:ℕ) := Nat.succ_pos 1
abbrev Bit := Fin 2

def read : SG.Vector 2 →+ Bit := AddMonoidHom.mk' (fun v => v (last 1)) (fun _ _ => rfl)

theorem read_injective : Function.Injective read := by
  intro v w h
  funext i
  fin_cases i
  · exact Subsingleton.elim (α:=Fin 1) _ _
  exact h

theorem neg_bit (a : Bit) : -a=a := by revert a;decide

theorem square (a : Bit) : a*a=a := by revert a;decide

theorem twice (a : Bit) : a+a=0 := by revert a;decide

theorem eps_sq : eps * eps=0 := by rw [← sq];exact tau_nil _

theorem eps_perm (z : RingAt 2) (a : ℤ) : Permitted h2 (eps*a) z := by
  simp [Permitted,eps,aug_zero]

theorem unit_digit : read (digit h2 eps eps)=1 := by
  have t := top (j:=1) (by decide) 1
  simpa [read,eps] using t

def chooseTwo (r : ℤ) := r*(r-1)/2

theorem choose_step (r : ℤ) : chooseTwo (r+1)=chooseTwo r+r := by
  unfold chooseTwo
  rw [show (r+1)*(r+1-1)=r*(r-1)+r*2 by ring]
  omega

theorem choose_negative (r : ℤ) : chooseTwo (-r)=chooseTwo r+r := by
  unfold chooseTwo
  rw [show -r*(-r-1)=r*(r-1)+r*2 by ring]
  omega

theorem choose_sum (r s : ℤ) : chooseTwo (r+s)=chooseTwo r+chooseTwo s+r*s := by
  induction s using Int.induction_on with
  | zero => simp [chooseTwo]
  | succ i e =>
    rw [← add_assoc,choose_step,e,choose_step]
    ring
  | pred i e =>
    have h := choose_step (r+(-↑i-1))
    have t := choose_step (-↑i-1)
    rw [add_assoc,sub_add_cancel] at h
    rw [sub_add_cancel] at t
    rw [e,t] at h
    linear_combination -h

end WilliamsSSE.Paper.Second
end
