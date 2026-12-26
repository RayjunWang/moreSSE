import Paper.ForbiddenSide

/-! # Shifts, degree and scalar products in both presentations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

namespace Side
variable (s : Side k)

theorem shallow (i j : I) : Deep N (s.E i j:S) := by
  rw [E,mul_comm (C _),Polynomial.coe_add,Polynomial.coe_neg,Polynomial.coe_mul _ (C _)]
  exact (s.low i j).neg.add ((shifted (s.v i) N).mul_right _)

theorem run_delay (i : I) (m : ℕ) : Deep N (s.run i m:S) := by
  rw [run,mul_comm (C _),Polynomial.coe_mul _ (C _)]
  exact (shifted _ _).mul_right _

theorem late (i j : I) : Deep N (s.Q i j:S) := by
  rw [Q,Polynomial.coe_add]
  exact (s.shallow i j).add (s.run_delay i _)

theorem short (i j : I) : Ends (4*N) (s.E i j) := by
  exact (s.high i j).neg.add (((s.stop i).shift N).const δ |>.mono (by omega))

theorem stop_Q (i j : I) : Ends (4*N) (s.Q i j) := by
  apply (s.short i j).add
  exact (((Ends.geom 2 (3*N)).shift N).const _).mono (by omega)

theorem boundary (i : I) :
    s.A i * B k = C (s.amp i) * z^(4*N) := by
  rw [A,B,← s.amplitude,map_mul,show 4*N=3*N+N by omega,pow_add]
  ring

theorem via (i j : I) :
    d*s.Q i j + s.A i * B k = d * -((s.U-1) i j) + C δ * z^N * ∑ t, s.U i t := by
  rw [s.boundary,s.split,Q,E,run,amp,map_mul,show 4*N=N+3*N by omega,pow_add]
  have e := geom_d (3*N)
  linear_combination C δ * C (s.u i) * z^N * e

theorem quotient (i : I) :
    d*s.correction i = (∑ t, s.U i t) * C β * z^(3*N) - s.A i := by
  rw [s.split,correction,A,x,map_mul]
  ring

end Side

end WilliamsSSE.Paper.Forbidden
end
