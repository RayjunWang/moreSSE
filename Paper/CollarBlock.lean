import Paper.CollarToll

/-! # A rank-one correction supported on the first two coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.Congruence Matrix
open Williams.StationaryTriangles Filter
open WilliamsSSE.Delay WilliamsSSE.Detection
open Factorial
variable {N k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {e : I ↪ ℕ} {v₀ : St (RingAt k)} {M : Type} [AddCommGroup M] [Module Z M]
  {P Q A B : Matrix I I Z} {g y : I → M}
open WilliamsSSE.Rotation (ids)
variable {V : M2} {W : M3} {b : Z}

def pinch : Block Slot := fromBlocks (!![1,0;1,0]) 0 0 1

def adjust : Block Slot := fromBlocks (!![-1,1;-1,1]) 0 0 0

def flag : Slot → Bool := Sum.elim (fun i => decide (i=0)) (fun _ => false)

def projection : Projection pinch where
  tag := flag
  square := by decide +kernel
  support := by
    rintro (i|⟨⟩) (j|⟨⟩)
    · fin_cases i <;> fin_cases j <;> decide +kernel
    · simp [pinch]
    · simp [pinch]
    simp [pinch]

def correction (b : Z) : M3 := 1+b • cm adjust

theorem fold (h : N < k) (w : reduce k b=0) : Fold N (correction b) :=
  free (E:=adjust) projection (by decide +kernel) (by decide +kernel) h w

theorem as_product (b : Z) :
    correction b = left (south 1 * east b * south (-1)) 0 := by
  apply Matrix.ext
  rintro (i|⟨⟩) (j|⟨⟩)
  · fin_cases i <;> fin_cases j <;>
      simp [correction,cm,adjust,left,south,east,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.one_apply,Matrix.single_apply,add_comm]
  · simp [correction,cm,adjust,left]
  · simp [correction,cm,adjust,left]
  simp [correction,cm,adjust,left]

theorem lift_one (w : reduce k b=0) :
    Saturation.Lift (k:=k) places 1 (correction b) := by
  rw [as_product]
  have t := (((south_lift 1 k).mul (east_lift b k)).mul (south_lift (-1) k)).pad 2 fresh
  rw [w,map_neg,rzero (by decide : (0:ℕ) ≠ 1),rneg (by decide : (1:ℕ) ≠ 0),mul_one,
    mul_inv_cancel] at t
  exact t


end WilliamsSSE.Paper.Collar
end
