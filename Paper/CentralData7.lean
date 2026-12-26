import Paper.CentralField7
import Paper.CentralResidue
import Paper.CentralBound

/-! # Integral data for the 7-state example -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model7

def A : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,0,1,1,3,0,0;
    1,0,0,0,3,0,0;
    0,1,0,0,3,0,0;
    0,0,1,0,3,0,0;
    0,0,0,0,0,0,1;
    1,1,1,1,10,0,0;
    1,1,1,1,0,1,0]

def B : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,0,1,1,3,0,0;
    1,0,0,0,0,0,0;
    0,1,0,0,0,0,0;
    0,0,1,0,0,0,0;
    0,0,0,0,0,0,1;
    4,5,6,3,10,0,0;
    4,5,6,3,0,1,0]

def forward : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2,2,2,1,3,0,0;
    1,2,2,1,3,0,0;
    1,1,2,1,3,0,0;
    1,1,1,1,3,0,0;
    0,0,0,0,0,0,1;
    4,5,6,3,10,0,0;
    4,5,6,3,0,1,0]

def backward : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1,0,1,1,0,0,0;
    1,-1,0,0,0,0,0;
    0,1,-1,0,0,0,0;
    0,0,1,-1,0,0,0;
    0,0,0,0,1,0,0;
    0,0,0,0,0,1,0;
    0,0,0,0,0,0,1]

def V : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0,0,0,0,1,0,0;
    0,0,0,0,0,0,1;
    1,1,1,1,0,1,0;
    2,2,3,2,22,0,0;
    2,3,4,2,27,0,22;
    25,26,26,24,33,22,27;
    75,75,98,74,523,27,33]

def W : Matrix (Fin 7) (Fin 7) ℤ :=
  !![-1,-39,-32,-46,0,-1,2;
    -5,34,10,46,-1,2,-2;
    0,-56,-10,-47,2,-2,2;
    -5,89,37,71,-2,2,-3;
    1,0,0,0,0,0,0;
    11,-28,-4,-24,1,-1,1;
    0,1,0,0,0,0,0]

def Ainv : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3,4,3,0,0,-3,0;
    3,3,4,0,0,-3,0;
    3,3,3,1,0,-3,0;
    1,0,0,-1,0,0,0;
    -1,-1,-1,0,0,1,0;
    -10,-10,-10,0,0,9,1;
    0,0,0,0,1,0,0]

theorem sparse : Sparse A :=
  ⟨by decide +kernel,by rw [sq];decide +kernel⟩

theorem crossA : forward * backward = ints A := by decide +kernel
theorem crossB : backward * forward = ints B := by decide +kernel

theorem value : evaluate forward backward= -3 := by decide +kernel

theorem unimodular : IsUnit (ints A) :=
  ⟨⟨ints A,Ainv,by decide +kernel,by decide +kernel⟩,rfl⟩

def cyclic : Cyclic A g7 :=
  ⟨V,W,by decide +kernel,by decide +kernel,by decide +kernel⟩

def A2 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,1,1,0,6,0,3;
    0,0,1,1,3,0,3;
    1,0,0,0,3,0,3;
    0,1,0,0,3,0,3;
    1,1,1,1,0,1,0;
    1,1,2,1,12,0,10;
    2,2,3,2,22,0,0]

theorem A_pow2 : A^2=A2 := by
  rw [show 2=1+1 by rfl,pow_add,pow_one]
  decide +kernel

def A3 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![4,4,3,3,6,3,6;
    3,4,4,3,6,3,3;
    3,3,4,4,3,3,3;
    4,3,3,3,3,3,3;
    2,2,3,2,22,0,0;
    11,12,12,11,15,10,12;
    2,3,4,2,27,0,22]

theorem A_pow3 : A^3=A3 := by
  rw [show 3=2+1 by rfl,pow_add,A_pow2,pow_one]
  decide +kernel

def A6 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![106,116,127,102,405,72,222;
    99,106,116,97,321,72,153;
    94,99,106,91,252,72,153;
    91,97,102,87,252,69,153;
    75,75,98,74,523,27,33;
    324,347,375,314,1011,238,555;
    135,158,209,135,1236,33,523]

theorem A_pow6 : A^6=A6 := by
  rw [show 6=3+3 by rfl,pow_add,A_pow3]
  decide +kernel

def A9 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![3607,3915,4563,3526,18003,2073,7419;
    3190,3424,3915,3110,14142,1974,5781;
    2957,3190,3607,2878,12504,1890,5682;
    2878,3110,3526,2802,12405,1821,5598;
    2524,2585,3164,2473,14218,1236,2241;
    10468,11294,12911,10205,46890,6460,20118;
    6062,6641,8474,6001,44598,2241,14218]

theorem A_pow9 : A^9=A9 := by
  rw [show 9=6+3 by rfl,pow_add,A_pow6,A_pow3]
  decide +kernel

theorem A_positive : ∀ i j : Fin 7, 0 < (A^9) i j := by rw [A_pow9];simp only [Fin.forall_fin_succ,Fin.forall_fin_zero];decide +kernel

def B2 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![0,1,1,0,0,0,3;
    0,0,1,1,3,0,0;
    1,0,0,0,0,0,0;
    0,1,0,0,0,0,0;
    4,5,6,3,0,1,0;
    5,6,7,4,12,0,10;
    9,11,13,7,22,0,0]

theorem B_pow2 : B^2=B2 := by
  rw [show 2=1+1 by rfl,pow_add,pow_one]
  decide +kernel

def B3 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![13,16,18,9,0,3,0;
    0,1,1,0,0,0,3;
    0,0,1,1,3,0,0;
    1,0,0,0,0,0,0;
    9,11,13,7,22,0,0;
    46,57,69,35,15,10,12;
    11,13,16,9,27,0,22]

theorem B_pow3 : B^3=B3 := by
  rw [show 3=2+1 by rfl,pow_add,B_pow2,pow_one]
  decide +kernel

def B6 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![316,395,475,240,99,69,84;
    33,40,50,28,84,0,69;
    28,33,40,22,69,0,0;
    13,16,18,9,0,3,0;
    322,397,472,248,523,27,33;
    1360,1684,2031,1046,1011,238,555;
    637,772,930,502,1236,33,523]

theorem B_pow6 : B^6=B6 := by
  rw [show 6=3+3 by rfl,pow_add,B_pow3]
  decide +kernel

def B9 : Matrix (Fin 7) (Fin 7) ℕ :=
  !![9337,11565,13950,7183,6906,1638,3861;
    1972,2389,2880,1556,3861,99,1638;
    1007,1240,1474,775,1638,84,99;
    316,395,475,240,99,69,84;
    10746,13270,15855,8273,14218,1236,2241;
    44878,55346,66640,34673,46890,6460,20118;
    27178,33240,39881,21177,44598,2241,14218]

theorem B_pow9 : B^9=B9 := by
  rw [show 9=6+3 by rfl,pow_add,B_pow6,B_pow3]
  decide +kernel

theorem B_positive : ∀ i j : Fin 7, 0 < (B^9) i j := by rw [B_pow9];simp only [Fin.forall_fin_succ,Fin.forall_fin_zero];decide +kernel

def route : Matrix (Fin 7) (Fin 7) ℕ :=
  !![2,2,2,1,3,0,0;
    1,2,2,1,3,0,0;
    1,1,2,1,3,0,0;
    1,1,1,1,3,0,0;
    0,0,0,0,0,0,1;
    4,5,6,3,10,0,0;
    4,5,6,3,0,1,0]

def returnPath : Matrix (Fin 7) (Fin 7) ℕ :=
  !![79,80,81,76,99,69,84;
    7,10,11,5,84,0,69;
    5,7,10,6,69,0,0;
    3,2,4,4,0,3,0;
    75,75,98,74,523,27,33;
    324,347,375,314,1011,238,555;
    135,158,209,135,1236,33,523]

theorem route_eq : forward=ints route := by decide +kernel

theorem delay_eq : backward * ints A^6=ints returnPath := by
  rw [← ints_pow,A_pow6]
  decide +kernel

end Model7

end WilliamsSSE.Paper.Central
end

