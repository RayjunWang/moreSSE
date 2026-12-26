import Paper.CharacterArithmetic
import Paper.ForwardDelta

/-!
# Projection of a signed word and the unit of delay
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n}

def project (i : Fin N) : SG.Vector N →+ ZMod (i.val+1) :=
  (coord i.val).comp (SG.project i.isLt)

theorem projected (i : Fin N) {X : ZMat m n} {v : SG.Vector N}
    (w : Chain (SG.rule N) (ints A) (ints B) X v) :
    Chain (rule i.val) (ints A) (ints B) X (project i v) := by
  have h := push_chain (SG.project i.isLt) w
  rw [SG.restrict_rule] at h
  exact push_chain (coord i.val) h

def unitCharge (A : Mat m m) (j : ℕ) : ZMod (j+1) :=
  (rule j).cost (ints A) (ints (1 : Mat m m))

theorem project_time (A : Mat m m) (i : Fin N) :
    project i (timeValue A N) = unitCharge A i.val := by
  have h := projected i (time_step A N)
  have k := push_chain (coord i.val) (time_step A (i.val+1))
  exact WilliamsSSE.Signed.unique h k

theorem projected_power (A : Mat m m) (i : Fin N) (a : ℕ) :
    Chain (rule i.val) (ints A) (ints A) (ints A ^ a) (a • unitCharge A i.val) := by
  have h := projected i (time_power A N a)
  rw [map_nsmul,project_time] at h
  exact h

end WilliamsSSE.Paper.CharacterAlgorithm
end
