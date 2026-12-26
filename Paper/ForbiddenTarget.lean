import Paper.ForbiddenCharge

/-! # The target side of the finite certificate -/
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

theorem short_rows (i : I) : Ends (2*N) (divided k i) := by
  have a := (diff_short (2*k)).mono (show 2*k ≤ 2*N by omega)
  have c := (diff_short (3*k)).mono (show 3*k ≤ 2*N by omega)
  have e := (diff_short (4*k)).mono (show 4*k ≤ 2*N by omega)
  fin_cases i
  · exact (a.add e).add c
  · exact c.neg.sub a
  · exact Ends.zero _

theorem expense (g : Data k) (i : I) : Fits (divided k i) (18*b*r^N) := by
  have a := diff_bound g (show 2*k ≤ 2*k by omega) (by omega)
  have c := diff_bound g (show 2*k ≤ 3*k by omega) (by omega)
  have e := diff_bound g (show 2*k ≤ 4*k by omega) (by omega)
  have := bp
  have := rp
  fin_cases i
  · exact ((a.add e).add c).relax (by linarith)
  · exact (c.neg.sub a).relax (by linarith [show 0 ≤ b*r^N by positivity])
  · exact Fits.zero (by positivity)

def target (g : Data k) : Side k where
  U := U k
  u := rowValue k
  v := divided k
  c := counts
  split := rows k
  lo := fun i => (row_bounds g i).1
  hi := fun i => (row_bounds g i).2
  enter := row_integer g
  integer := integers g
  low := fun i j => (entries g i j).early
  high := fun i j => (entries g i j).late
  stop := short_rows
  budget := count_le
  charge := fun i j => (entries g i j).bound
  cost := expense g

theorem source_err (g : Data k) (i j : I) : (source g).E i j = 0 := by
  simp [Side.E,source]

theorem x_source (g : Data k) : (source g).x = fun _ => β := by
  ext i
  simp [Side.x,source]

end WilliamsSSE.Paper.Forbidden
end
