import Paper.CentralField5
import Paper.CentralResidue
import Paper.CentralBound

/-! # Integral data for the 5-state example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model5

def A : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,1,0,0,0;
    0,0,1,0,1;
    1,0,0,1,0;
    1,1,0,0,1;
    1,0,0,0,0]

def B : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,1,1,0,0;
    0,0,1,0,0;
    0,0,0,1,0;
    1,1,0,0,1;
    1,0,1,0,0]

def forward : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,1,0,0;
    0,1,0,1,0;
    1,1,1,0,0;
    0,1,1,1,0;
    0,0,0,0,1]

def backward : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,1,0,0;
    0,-1,0,1,0;
    1,1,-1,0,0;
    0,1,1,-1,1;
    1,0,0,0,0]

def V : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0;
    1,1,0,0,0;
    1,1,1,0,1;
    3,1,1,1,1;
    6,4,1,1,2]

def W : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0;
    -1,1,0,0,0;
    0,2,1,1,-1;
    -2,0,-1,1,0;
    0,-3,0,-1,1]

def Ainv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,0,0,1;
    1,0,0,0,-1;
    1,1,0,-1,0;
    0,0,1,0,-1;
    -1,0,0,1,0]

theorem sparse : Sparse A :=
  ⟨by decide +kernel,by rw [sq];decide +kernel⟩

theorem crossA : forward * backward = ints A := by decide +kernel
theorem crossB : backward * forward = ints B := by decide +kernel

theorem value : evaluate forward backward= -3 := by decide +kernel

theorem unimodular : IsUnit (ints A) :=
  ⟨⟨ints A,Ainv,by decide +kernel,by decide +kernel⟩,rfl⟩

def cyclic : Cyclic A g5 :=
  ⟨V,W,by decide +kernel,by decide +kernel,by decide +kernel⟩

def A2 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,1,1,0,1;
    2,0,0,1,0;
    2,2,0,0,1;
    2,1,1,0,1;
    1,1,0,0,0]

theorem A_pow2 : A^2=A2 := by
  rw [show 2=1+1 by rfl,pow_add,pow_one]
  decide +kernel

def A3 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![3,1,1,1,1;
    3,3,0,0,1;
    3,2,2,0,2;
    4,2,1,1,1;
    1,1,1,0,1]

theorem A_pow3 : A^3=A3 := by
  rw [show 3=2+1 by rfl,pow_add,A_pow2,pow_one]
  decide +kernel

def A6 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![20,11,7,4,8;
    19,13,4,3,7;
    23,15,9,3,11;
    26,15,8,5,10;
    10,7,4,1,5]

theorem A_pow6 : A^6=A6 := by
  rw [show 6=3+3 by rfl,pow_add,A_pow3]
  decide +kernel

def A7 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![39,24,11,7,15;
    33,22,13,4,16;
    46,26,15,9,18;
    49,31,15,8,20;
    20,11,7,4,8]

theorem A_pow7 : A^7=A7 := by
  rw [show 7=6+1 by rfl,pow_add,A_pow6,pow_one]
  decide +kernel

def A9 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![138,83,46,24,57;
    127,79,37,22,50;
    164,103,55,26,70;
    177,107,57,31,72;
    72,46,24,11,31]

theorem A_pow9 : A^9=A9 := by
  rw [show 9=6+3 by rfl,pow_add,A_pow6,A_pow3]
  decide +kernel

theorem A_positive : ∀ i j : Fin 5, 0 < (A^9) i j := by rw [A_pow9];simp only [Fin.forall_fin_succ,Fin.forall_fin_zero];decide +kernel

def B2 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,1,2,1,0;
    0,0,0,1,0;
    1,1,0,0,1;
    2,1,3,0,0;
    1,1,1,1,0]

theorem B_pow2 : B^2=B2 := by
  rw [show 2=1+1 by rfl,pow_add,pow_one]
  decide +kernel

def B3 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![2,2,2,2,1;
    1,1,0,0,1;
    2,1,3,0,0;
    2,2,3,3,0;
    2,2,2,1,1]

theorem B_pow3 : B^3=B3 := by
  rw [show 3=2+1 by rfl,pow_add,B_pow2,pow_one]
  decide +kernel

def B6 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![16,14,18,11,5;
    5,5,4,3,3;
    11,8,13,4,3;
    18,15,22,13,4;
    14,12,15,8,5]

theorem B_pow6 : B^6=B6 := by
  rw [show 6=3+3 by rfl,pow_add,B_pow3]
  decide +kernel

def B9 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![114,96,129,70,35;
    35,31,37,22,13;
    70,57,79,37,22;
    129,107,149,79,37;
    96,81,107,57,31]

theorem B_pow9 : B^9=B9 := by
  rw [show 9=6+3 by rfl,pow_add,B_pow6,B_pow3]
  decide +kernel

theorem B_positive : ∀ i j : Fin 5, 0 < (B^9) i j := by rw [B_pow9];simp only [Fin.forall_fin_succ,Fin.forall_fin_zero];decide +kernel

def route : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,0,1,0,0;
    0,1,0,1,0;
    1,1,1,0,0;
    0,1,1,1,0;
    0,0,0,0,1]

def returnPath : Matrix (Fin 5) (Fin 5) ℕ :=
  !![23,15,9,3,11;
    7,2,4,2,3;
    16,9,2,4,4;
    26,20,9,2,13;
    20,11,7,4,8]

theorem route_eq : forward=ints route := by decide +kernel

theorem delay_eq : backward * ints A^6=ints returnPath := by
  rw [← ints_pow,A_pow6]
  decide +kernel

end Model5

end WilliamsSSE.Paper.Central
end

