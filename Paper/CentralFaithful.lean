import Paper.CentralScalar

/-! # Faithfulness over an order with independent powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {g : Fin n → ℤ} {z : R}

def Free (n : ℕ) (z : R) : Prop :=
  ∀ c : Fin n → ℤ, ∑ i, (c i:R)*z^i.val=0 → ∀ i, c i=0

theorem matrix_from_powers (r : Free n z) (X Y : ZMat n)
    (e : over R X *ᵥ powerVec n z=over R Y *ᵥ powerVec n z) : X=Y := by
  ext i j
  apply sub_eq_zero.mp
  have u := congrFun e i
  rw [mulVec,mulVec,dotProduct,dotProduct] at u
  refine r (fun k => X i k - Y i k) ?_ j
  simp only [Int.cast_sub,sub_mul,sum_sub_distrib]
  exact sub_eq_zero.mpr u

theorem faithful (c : Cyclic A g) (s : 0 < n) (w : Relation g z)
    (r : Free n z) : Function.Injective (lines b c s w) := by
  intro x y e
  have a := congrArg Units.val e
  rw [lines_val,lines_val] at a
  apply matrix_inj
  apply c.inj
  apply matrix_from_powers r
  rw [commutes_line s w (c.commutes x),commutes_line s w (c.commutes y),a]

theorem negative (c : Cyclic A g) (s : 0 < n) (w : Relation g z)
    (r : Free n z) (x : group A b) (t : lines b c s w x= -1) : matrix x= -1 := by
  have a := congrArg Units.val t
  rw [lines_val,Units.val_neg,Units.val_one] at a
  apply c.inj
  apply matrix_from_powers r
  have v : c.transport (-1)= -1 := by simp [Cyclic.transport,c.left]
  have m : over R (-1:ZMat n) = -1 := by rw [over,map_neg,map_one]
  rw [v,m,neg_mulVec,one_mulVec,commutes_line s w (c.commutes x),a,neg_one_smul]

end WilliamsSSE.Paper.Central
end
