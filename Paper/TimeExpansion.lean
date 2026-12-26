import Paper.TimeRest

/-! # Two modular clearings reduce symbol evaluation to explicit rotations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

def monomialCost (N j i : ℕ) : SG.Vector N :=
  if j = 0 then 0 else i • SG.rotation N (j+(i-1)+1) 1

theorem monomialCost_eq (h : 0 < N) {i : ℕ} (e : i ≠ 0) (j : ℕ) :
    digit h (tau N^j) (tau N^i) = monomialCost N j i := by
  unfold monomialCost
  split
  next u => rw [u,pow_zero,Symbols.one_digit]
  next u =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
    rw [monomials h (Nat.pos_of_ne_zero u)]
    rfl

theorem split_digit (h : 0 < N) (i : Fin N) (y : RingAt N) :
    digit h (tau N^i.val) y =
    if i.val = 0 then 0 else
      -∑ j : Fin N, weightAt h y (tau N^i.val) j • monomialCost N j.val i.val := by
  split
  next e => rw [e,pow_zero,Symbols.one_digit]
  next e =>
    have p : Permitted h (tau N^i.val) y :=
      Permitted.either.mpr (Or.inl (by rw [map_pow,aug_zero,zero_pow e]))
    rw [digit_skew p,expand_digit p.symm]
    simp only [monomialCost_eq h e]

end WilliamsSSE.Paper.Fast
end
