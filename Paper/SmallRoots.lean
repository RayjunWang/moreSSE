import Paper.SmallCommutator

/-! # Root multiplication as two simultaneous column updates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

def twist : Z := X - X^2

def plusWord : M2 :=
  east X * south (X^2) * east (X^2-X) * south (-X) * east (-(X^2)) * south twist

def oddWord : M2 :=
  east twist * south X * east (-X) * south (-twist) * east 1 * south (-(X^2)) * east (-1)

theorem east_entries (a : Z) : east a = !![1,a;0,1] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [east]

theorem east_mul (a b c d t : Z) :
    !![a,b;c,d] * east t = !![a,a*t+b;c,c*t+d] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [east_entries,Matrix.mul_apply,Fin.sum_univ_two]

theorem south_mul (a b c d t : Z) :
    !![a,b;c,d] * south t = !![a+b*t,b;c+d*t,d] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [south,Matrix.one_apply,Matrix.single_apply,Matrix.mul_apply,Fin.sum_univ_two]

def ninth : PairTable :=
  !![[0,0,0,0,-1,0,2,-1], [0,0,-1,1,-1,1,-2,1];
     [0,0,1,-1,-1,1], [0,0,0,0,1,-1]]

def tenth : PairTable :=
  !![[0,0,0,0,0,1,-1,-1,2,-1], [0,0,0,-1,1,0,-1,1];
     [0,0,0,1,-1,0,-1,2,-1], [0,0,0,0,0,-1,1]]

def other : PairTable :=
  !![[0,0,0,0,0,-1,1], [0,0,0,1,-1,0,1,-1];
     [0,0,0,-1,1,0,1,-2,1], [0,0,0,0,0,1,-1,-1,2,-1]]

theorem nine_product : oddWord = twoRows ninth := by
  rw [oddWord,east_entries twist,south_mul,east_mul,south_mul,east_mul,south_mul,east_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twist,twoRows,ninth,poly,sequence,Matrix.one_apply] <;> ring

theorem ten_product : plusWord = twoRows tenth := by
  rw [plusWord,east_entries X,south_mul,east_mul,south_mul,east_mul,south_mul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twist,twoRows,tenth,poly,sequence,Matrix.one_apply] <;> ring

theorem ten_inverse : (twoRows tenth).adjugate = twoRows other := by
  rw [adjugate_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [twoRows,tenth,other,poly,sequence,Matrix.one_apply] <;> ring

end WilliamsSSE.Paper.SmallGraphs
end

