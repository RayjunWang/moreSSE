import Paper.CentralGroup

/-! # The second coordinate as a character on the integral centralizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]

def reverse (x : group A b) := matrix x⁻¹ * ints A

theorem forward_eq (x : group A b) : matrix x * reverse x = ints A := by
  rw [reverse,← mul_assoc,mul_inv,one_mul]

theorem reverse_eq (x : group A b) : reverse x * matrix x = ints A := by
  rw [reverse,mul_assoc,(comm x).eq,← mul_assoc,inv_mul,one_mul]

def charge (x : group A b) := (SG.rule 2).cost (matrix x) (reverse x)

theorem additive (x y : group A b) : charge (x*y)=charge x+charge y := by
  have l : matrix y * reverse (x*y)=reverse x := by
    rw [reverse,_root_.mul_inv_rev,matrix_mul,← mul_assoc,← mul_assoc,mul_inv,one_mul,reverse]
  have r : reverse (x*y)*matrix x=reverse y := by
    rw [reverse,_root_.mul_inv_rev,matrix_mul,mul_assoc _ (ints A),(comm x).eq,
      ← mul_assoc,mul_assoc _ (matrix x⁻¹),inv_mul,mul_one,reverse]
  rw [charge,matrix_mul,← (SG.rule 2).triangle,l,r];rfl

theorem zero : charge (1:group A b)=0 := by
  have e := additive (1:group A b) 1
  rw [one_mul] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

def parity (A : Mat n n) (b : Bool) : group A b →* Multiplicative Bit where
  toFun x := Multiplicative.ofAdd (Second.read (charge x))
  map_one' := by rw [zero,map_zero];rfl
  map_mul' x y := by rw [additive,map_add];rfl

theorem parity_eq (u : Sparse A) (x : group A b) :
    (parity A b x).toAdd=(Second.evaluate (matrix x) (reverse x):Bit) :=
  u.detect (forward_eq x) (reverse_eq x)

theorem parity_zero {x : group A b} (h : parity A b x=1) : charge x=0 := by
  apply read_injective
  rw [map_zero]
  exact congrArg Multiplicative.toAdd h

end WilliamsSSE.Paper.Central
end
