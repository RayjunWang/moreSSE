import Paper.CentralChar

/-! # Polynomial representatives and reductions for the three septic units -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField

namespace Model7

def series (c : Fin 7 → ℤ) : ℤ[X] := ∑ i, C (c i) * X^i.val

theorem evaluate_series (c : Fin 7 → ℤ) :
    aeval (ints A) (series c) =
      c 0 • (1 : ZMat 7) + (c 1 • ints A +
      (c 2 • ints A2 + (c 3 • ints A3 + (c 4 • ints (A2*A2) +
      (c 5 • ints (A2*A3) + c 6 • ints A6))))) := by
  have e : A^4=A2*A2 := by rw [← A_pow2,← pow_add]
  have f : A^5=A2*A3 := by rw [← A_pow2,← A_pow3,← pow_add]
  norm_num [series,Fin.sum_univ_succ,← ints_pow,A_pow2,A_pow3,A_pow6,e,f]
  rfl

def residues (M : ZMat 7) := M.map (Int.castRingHom (ZMod 4))

theorem forward_1 :
    aeval (ints A) (series ![2518,3210,328,-414,-2317,-503,380]) = X1 := by
  rw [evaluate_series]
  decide +kernel

theorem forward_2 :
    aeval (ints A) (series ![-420,1207,4871,7066,6267,2014,585]) = X2 := by
  rw [evaluate_series]
  decide +kernel

theorem forward_3 :
    aeval (ints A) (series ![533,6625,11032,9285,7209,524,523]) = X3 := by
  rw [evaluate_series]
  decide +kernel

theorem reverse_mod_1 :
    residues (aeval (ints A) (series ![2,2,2,2,2,1,3])) = residues Z1 := by
  rw [evaluate_series]
  decide +kernel

theorem reverse_mod_2 :
    residues (aeval (ints A) (series ![0,1,1,1,1,1,0])) = residues Z2 := by
  rw [evaluate_series]
  decide +kernel

theorem reverse_mod_3 :
    residues (aeval (ints A) (series ![1,3,3,1,3,2,3])) = residues Z3 := by
  rw [evaluate_series]
  decide +kernel

end Model7

end WilliamsSSE.Paper.Central
end
