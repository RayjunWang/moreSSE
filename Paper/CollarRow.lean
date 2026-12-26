import Paper.CollarSweep

/-! # A square-zero row change of depth greater than the cutoff -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}

open Elementary Filter
variable {P Q : Matrix I I Z} {g f : I → M} {w : ℕ}

theorem nil (e : F*E=E) (t : E*F=0) : E*E=0 := by
  calc
    _ = E * (F*E) := by rw [e]
    _ = 0 := by rw [← mul_assoc,t,zero_mul]

theorem row (π : Projection F) (e : F*E=E) (t : E*F=0) (hu : N < d) (sz : w+d ≤ H)
    (a : Fits w P) (b : Fits w (factor d E*P))
    (m : Model P (Marks.cols g (factor d E))) :
    Link N (companion H P) (companion H (factor d E*P))
      (labels H (Marks.cols g (factor d E))) (labels H g) := by
  have z := nil e t
  have l : d ≤ H := by omega
  have o := model (a.mono (by omega : w ≤ H)) m
  have v := step (before_climbs hu E) (bounded H (lane_pos P)) (before_zero z d)
    (row_relation z (lane_pos P) (by omega) l) o
  apply finish_link v (fixed_before l z)
  have q := quiet (H := H) (N := N) π (lane_pos (factor d E*P))
    (x := -(H:ℤ)) (y := -(H:ℤ)+d-1)
    (fun s h => b.lo s (by omega)) e t (by omega) (by omega) (by omega)
  rw [row_change E a.1 (by omega)] at q
  rw [companion,row_change _ a.1 (by omega)]
  exact q


end WilliamsSSE.Paper.Collar
end
