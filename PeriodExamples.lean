import Paper.PeriodExample

/-!
# Counts of orbits, including missing least periods

The three-vertex graph has a 2-cycle and a 3-cycle meeting at one vertex.
It has points fixed by the sixth power of the shift and no orbit of least
period six. The remaining checks include division by the size of an orbit.
-/
set_option autoImplicit false
namespace WilliamsSSE.PeriodExamples
open Paper.PeriodEstimate Signed

def binary : Mat 1 1 := fun _ _ => 2

#guard orbits binary 1 == 2
#guard orbits binary 2 == 1
#guard orbits binary 6 == 9
#guard leastCut binary == 2
#guard orbits mixed 5 == 1
#guard orbits mixed 6 == 0
#guard orbits mixed 7 == 1
#guard lastMissing mixed 10 == 6
#guard orbits (0 : Mat 0 0) 1 == 0

end WilliamsSSE.PeriodExamples
