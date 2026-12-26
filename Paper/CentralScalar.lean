import Paper.CentralLine

/-! # Evaluation on the companion eigenline is multiplicative -/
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

def firstEntry (s : 0 < n) (z : R) (X : ZMat n) :=
  (over R X *ᵥ powerVec n z) ⟨0,s⟩

theorem commutes_line (s : 0 < n) (w : Relation g z)
    (p : Commute (companion g) X) :
    over R X *ᵥ powerVec n z=firstEntry s z X • powerVec n z := by
  refine line s g z _ ?_
  rw [mulVec_mulVec,← over_mul,p.eq,over_mul,← mulVec_mulVec,acts w,mulVec_smul]

theorem entry_mul (s : 0 < n) (w : Relation g z)
    (p : Commute (companion g) Y) (X : ZMat n) :
    firstEntry s z (X*Y)=firstEntry s z X*firstEntry s z Y := by
  rw [firstEntry,over_mul,← mulVec_mulVec,commutes_line s w p,mulVec_smul,
    Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem entry_one (s : 0 < n) (z : R) : firstEntry s z 1=1 := by
  have a : over R (1:ZMat n)=1 := map_one (Int.castRingHom R).mapMatrix
  rw [firstEntry,a,one_mulVec,powerVec]
  exact pow_zero _

def entryMap (b : Bool) (c : Cyclic A g) (s : 0 < n) (w : Relation g z) :
    group A b →* R where
  toFun x := firstEntry s z (c.transport (matrix x))
  map_one' := by rw [matrix_one,c.one,entry_one]
  map_mul' x y := by
    rw [matrix_mul,c.mul,entry_mul s w (c.commutes y)]

def lines (b : Bool) (c : Cyclic A g) (s : 0 < n) (w : Relation g z) :
    group A b →* Rˣ := (entryMap b c s w).toHomUnits

theorem lines_val (c : Cyclic A g) (s : 0 < n) (w : Relation g z) (x : group A b) :
    (lines b c s w x).val=firstEntry s z (c.transport (matrix x)) := rfl

end WilliamsSSE.Paper.Central
end
