import Paper.CentralParity

/-! # Integral changes of basis with one cyclic row -/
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

def companion (g : Fin n → ℤ) : ZMat n := Matrix.of fun i j =>
  if i.val+1 < n then (if i.val+1=j.val then 1 else 0) else g j

structure Cyclic (A : Mat n n) (g : Fin n → ℤ) where
  V : ZMat n
  U : ZMat n
  left : V*U=1
  right : U*V=1
  change : V*ints A*U=companion g

def Cyclic.transport (c : Cyclic A g) (X : ZMat n) := c.V*X*c.U

theorem Cyclic.mul (c : Cyclic A g) (X Y : ZMat n) :
    c.transport (X*Y)=c.transport X*c.transport Y := by
  simp only [transport,mul_assoc]
  rw [← mul_assoc c.U,c.right,one_mul]

theorem Cyclic.one (c : Cyclic A g) : c.transport 1=1 := by
  rw [transport,mul_one,c.left]

theorem Cyclic.inj (c : Cyclic A g) : Function.Injective c.transport := by
  intro X Y e
  have p (B : ZMat n) : c.U*c.transport B*c.V=B := by
    rw [transport,← mul_assoc,← mul_assoc,c.right,one_mul,mul_assoc,c.right,mul_one]
  exact (p X).symm.trans (by rw [e,p])

theorem Cyclic.commutes (c : Cyclic A g) (x : group A b) :
    Commute (companion g) (c.transport (matrix x)) := by
  have v : c.transport (ints A)=companion g := c.change
  rw [← v]
  exact show c.transport _ * c.transport _ = c.transport _ * c.transport _ by
    rw [← c.mul,← c.mul,(comm x).eq]

def Relation (g : Fin n → ℤ) (z : R) : Prop := z^n=∑ i, (g i:R)*z^i.val

def powerVec (n : ℕ) (z : R) (i : Fin n) := z^i.val

def over (R : Type) [CommRing R] (X : ZMat n) := (Int.castRingHom R).mapMatrix X

theorem over_mul (X Y : ZMat n) : over R (X*Y)=over R X*over R Y :=
  map_mul (Int.castRingHom R).mapMatrix X Y

end WilliamsSSE.Paper.Central
end
