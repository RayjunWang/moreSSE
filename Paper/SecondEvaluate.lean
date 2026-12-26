import Paper.SecondAdvance

/-! # A signed integer evaluation of the second pivot coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}
variable {i u : Fin n} {j q : Fin l}

def sumAt (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (j : Fin l) :=
  localCharge (partialProduct A B i j j) (transit A B i j.val j)
    (returns A B i j.val) (A i j) (B j i)

def evaluate (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ) :=
  ∑ i, ∑ j, sumAt A B i j

theorem transaction (p : Pattern A B i j.val F) :
    read (reward h2 F j) = (sumAt A B i j:Bit) := by
  rw [reward,p.mat j j le_rfl le_rfl,if_pos rfl,p.col j le_rfl,p.row j le_rfl,p.endpt]
  exact crossing_eq _ _ _ _ _

theorem arithmetic (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ) :
    read (Scan.total h2 A B)=(evaluate A B:Bit) := by
  simp only [Scan.total,score,evaluate,map_sum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact transaction (pattern A B i j.isLt.le)

theorem vanishes (u v : ℕ → ℕ) : Transport.pairSum h2 u v = 0 := by
  apply sum_eq_zero
  intro a w
  apply sum_eq_zero
  intro b z
  split
  next lt =>
    have l := mem_Icc.mp z
    rw [Transport.high_pair h2 (.inl (by omega : 2 ≤ a)),smul_zero]
  rfl

theorem endpoint_zero (E : Signed.Mat n n) : Transport.endpoint h2 E=0 := by
  simp [Transport.endpoint,Transport.crossingSum,vanishes]

end WilliamsSSE.Paper.Second
end
