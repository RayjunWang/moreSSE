import Paper.CentralData5

/-! # Explicit commuting units and their second charges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast

namespace Model5

abbrev H := group A true

def X0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,1,0,0,0;
    0,0,1,0,1;
    1,0,0,1,0;
    1,1,0,0,1;
    1,0,0,0,0]

def Y0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,0,0,1;
    1,0,0,0,-1;
    1,1,0,-1,0;
    0,0,1,0,-1;
    -1,0,0,1,0]

def Z0 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,0,0,0;
    0,1,0,0,0;
    0,0,1,0,0;
    0,0,0,1,0;
    0,0,0,0,1]

def XP0 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,1,0,0,0;
    0,0,1,0,1;
    1,0,0,1,0;
    1,1,0,0,1;
    1,0,0,0,0]

def ZP0 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1,0,0,0,0;
    0,1,0,0,0;
    0,0,1,0,0;
    0,0,0,1,0;
    0,0,0,0,1]

def unit0 : H :=
  ⟨⟨X0,Y0,by decide +kernel,by decide +kernel⟩,
    show Commute (ints A) X0 from
      (show ints A * X0=X0 * ints A by decide +kernel),
    fun _ => ⟨⟨0,XP0,by
      change X0 * ints A^0=_
      rw [pow_zero,mul_one]
      decide +kernel⟩,
      ⟨1,ZP0,by change Y0*ints A^1=_;rw [pow_one];decide +kernel⟩⟩⟩

theorem matrix0 : matrix unit0=X0 := rfl

theorem reverse0 : reverse unit0=Z0 := by
  change Y0*ints A=Z0
  decide +kernel

theorem value0 : evaluate X0 Z0= 0 := by decide +kernel

theorem vanishes0 : parity A true unit0=1 := by
  apply Multiplicative.toAdd.injective
  rw [parity_eq sparse,matrix0,reverse0,value0]
  decide +kernel

def X1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1,0,-1,1,-1;
    -1,2,1,-2,2;
    0,-2,1,1,0;
    1,1,-1,0,0;
    0,-1,1,0,0]

def Y1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,0,1,1;
    2,1,0,-1,0;
    2,1,0,-1,1;
    2,1,1,-1,-1;
    -1,0,1,1,-1]

def Z1 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2,1,0,0,1;
    1,1,1,0,0;
    2,1,1,0,0;
    1,1,1,1,0;
    0,0,0,1,1]

def XP1 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![22,18,4,2,9;
    15,6,14,2,11;
    29,13,4,9,6;
    26,20,9,2,13;
    13,4,2,5,2]

def ZP1 : Matrix (Fin 5) (Fin 5) ℕ :=
  !![2,1,0,0,1;
    1,1,1,0,0;
    2,1,1,0,0;
    1,1,1,1,0;
    0,0,0,1,1]

def unit1 : H :=
  ⟨⟨X1,Y1,by decide +kernel,by decide +kernel⟩,
    show Commute (ints A) X1 from
      (show ints A * X1=X1 * ints A by decide +kernel),
    fun _ => ⟨⟨7,XP1,by
      change X1 * ints A^7=_
      rw [← ints_pow,A_pow7]
      decide +kernel⟩,
      ⟨1,ZP1,by change Y1*ints A^1=_;rw [pow_one];decide +kernel⟩⟩⟩

theorem matrix1 : matrix unit1=X1 := rfl

theorem reverse1 : reverse unit1=Z1 := by
  change Y1*ints A=Z1
  decide +kernel

theorem value1 : evaluate X1 Z1= 4 := by decide +kernel

theorem vanishes1 : parity A true unit1=1 := by
  apply Multiplicative.toAdd.injective
  rw [parity_eq sparse,matrix1,reverse1,value1]
  decide +kernel

def X2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,0,0,0,0;
    0,-1,0,0,0;
    0,0,-1,0,0;
    0,0,0,-1,0;
    0,0,0,0,-1]

def Y2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,0,0,0,0;
    0,-1,0,0,0;
    0,0,-1,0,0;
    0,0,0,-1,0;
    0,0,0,0,-1]

def Z2 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1,-1,0,0,0;
    0,0,-1,0,-1;
    -1,0,0,-1,0;
    -1,-1,0,0,-1;
    -1,0,0,0,0]

theorem minus_value : evaluate (-1:ZMat 5) (-ints A)= -1 := by decide +kernel

end Model5

end WilliamsSSE.Paper.Central
end

