import Paper.ScanTail
import Paper.SymbolOne

/-! # Exactly one crossing per row can contribute -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}
variable {F : Board l N} {U : RingAt N}
variable {i j u : Fin (n+1)} {w : ℕ → ℤ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ}

theorem axis (h : 0 < N) (x : RingAt N) :
    crossing h 1 (-tau N) (-x) 1 = digit h x (tau N) := by
  have e : det 1 (-tau N) (-x) 1 = 1-x*tau N := by unfold det;ring
  have t : recip (1-x*tau N) = Residues.inv x (tau N) := by
    rw [recip,sub_sub_cancel,Residues.inv]
  have f := digit_difference (tau_good h x) (tau_good h 0)
  rw [digit_zero,zero_sub,zero_sub,mul_comm] at f
  rw [crossing,one_digit,add_zero,e,t,neg_neg,digit_skew (tau_good h _).symm,← f,neg_neg]

theorem off_center (h : 0 < N) (v : u ≠ i) :
    reward h (state N w i u.val) u = 0 := by
  rw [reward,state_diag le_rfl,state_col le_rfl,if_neg v,crossing,one_digit,neg_zero,digit_zero,
    zero_add]

theorem single_score (h : 0 < N) (w : ℕ → ℤ) (i : Fin (n+1)) :
    score h (scan N (companion n w) i) = digit h (- (state N w i i.val).c i) (tau N) := by
  rw [score,sum_eq_single i]
  · change reward h (state N w i i.val) i = _
    rw [reward,state_diag le_rfl,state_col le_rfl,if_pos rfl,endpt le_rfl,← axis,neg_neg]
  · intro u _ ne
    exact off_center h ne
  simp

end WilliamsSSE.Paper.Scan
end
