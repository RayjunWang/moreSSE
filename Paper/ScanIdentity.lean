import Paper.ScanPlacement

/-! # Proof of zero total, including arbitrary diagonal entries -/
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

theorem Fixed.zero {i j : Fin l} (t : Fixed i F j.val) (g : Good h F j.val) :
    reward h F j=0 := by
  rw [reward,t.row j le_rfl]
  rcases lt_trichotomy j i with v|rfl|v
  · rw [if_neg v.ne',t.before v.le,unit_right (by rw [g.diag j j le_rfl le_rfl,if_pos rfl])]
  · rw [if_pos rfl,t.block j j le_rfl le_rfl le_rfl,if_pos rfl,t.before le_rfl,
      negative_one (g.col j)]
  rw [if_neg v.ne,t.block j j le_rfl le_rfl v.le,if_pos rfl,unit_left]

theorem identity (h : 0 < N) (C : Matrix (Fin l) (Fin l) ℤ) : total h 1 C=0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  exact (fixed_through (fixed_start i C N) j.isLt.le).zero
    (good_through (good_start h 1 C i) j.isLt.le)

end WilliamsSSE.Paper.Scan
end
