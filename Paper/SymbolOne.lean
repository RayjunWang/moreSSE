import Paper.ResidueAddition

/-! # The Dennis–Stein symbol with first argument one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem ds_one {u v : R} (e : (1-u)*v=1) : ds 1 u v=1 := by
  have z : swap 0 1 (-1:R) (-1) = V 1 * U (-1) * V 1 := by
    rw [swap_alt ne minus_sq,neg_neg]
  have t : swap 0 1 (-1:R) (-1) * U v = V (-v) * swap 0 1 (-1) (-1) := by
    rw [U,swap_upper ne minus_sq,neg_neg,one_mul,mul_neg_one]
  have r : root 1 0 u = V 1 * V (-(1-u)) := by
    rw [V,V,← radd ne.symm,show (1:R)+ -(1-u)=u by ring]
  have s : root 1 0 (-(u*v)) = V (-v) * V 1 := by
    rw [V,V,← radd ne.symm,show -(u*v)= -v+1 by linear_combination e]
  rw [ds,mul_inv_eq_one,one_mul,one_mul,r,s,diagonal,← rot_minus ne ((mul_comm _ _).trans e)]
  change _ = swap 0 1 (-1) (-1) * (U v * V (-(1-u)) * U v)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,t,z]
  simp only [V,U,mul_assoc]

theorem one_digit (h : 0 < N) (x : RingAt N) : digit h 1 x = 0 := by
  by_cases g : Permitted h 1 x
  · apply Residues.ext (h:=h)
    have u := g.unit
    rw [one_mul] at u
    rw [Residues.read g g.unit,ds_one u,neg_zero,encode_zero]
    rfl
  rw [digit,dif_neg g]

end WilliamsSSE.Paper.Symbols
end
