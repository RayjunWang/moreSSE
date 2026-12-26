import Paper.ScanRead

/-! # Zero charges when a letter changes only the placement of a matrix -/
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

theorem second_zero (h : 0 < N) (x : RingAt N) : digit h x 0=0 := by
  rw [digit_skew (show Permitted h x 0 by simp [Permitted]),digit_zero,neg_zero]

theorem unit_right (u : aug h a=1) (b : RingAt N) : crossing h a b 0 1=0 := by
  rw [crossing,zero_mul,second_zero,zero_add,det,mul_one,mul_zero,sub_zero,reciprocal u,
    sub_self,zero_mul,second_zero]

theorem unit_left (h : 0 < N) (b d : RingAt N) : crossing h 1 b 0 d=0 := by
  rw [crossing,zero_mul,second_zero,one_digit,add_zero]

theorem negative_one (u : aug h b=0) : crossing h 1 b (-1) 1=0 := by
  have f : Permitted h 1 (-b) := by simp [Permitted,u]
  have g : Permitted h 0 (-b) := by simp [Permitted]
  have t := digit_difference f g
  rw [one_digit,digit_zero,sub_zero,zero_sub,mul_comm] at t
  have d : recip (det 1 b (-1) 1)=Residues.inv 1 (-b) := by
    rw [recip,det,one_mul,sub_sub_cancel,Residues.inv,one_mul]
    congr 1
    ring
  have p : Permitted h (-b) (-1*Residues.inv 1 (-b)) := by simp [Permitted,u]
  rw [crossing,one_digit,add_zero,d,digit_skew p,← t,neg_zero]

end WilliamsSSE.Paper.Scan
end
