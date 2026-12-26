import Paper.TraceArray
open WilliamsSSE.Paper.RegularTrace
set_option autoImplicit false

namespace TraceChecks
-- In the dual numbers, only the scalar coefficient is observed.
def dual : Fin 2 → Block 2 := ![(1 : Block 2),!![0,0;1,0]]
#guard test dual ![0,1]
#guard test dual ![0,0]
#guard !(test dual ![1,0])
#guard !(test dual ![-1/3,4])
-- Matrix units in the order E11 E12 E21 E22.
def square : Fin 4 → Block 4 := ![
  !![1,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0],
  !![0,0,1,0;0,0,0,1;0,0,0,0;0,0,0,0],
  !![0,0,0,0;0,0,0,0;1,0,0,0;0,1,0,0],
  !![0,0,0,0;0,0,0,0;0,0,1,0;0,0,0,1]]
#guard !(test square ![0,1,0,0])
#guard !(test square ![1,0,0,-1])
#guard test square 0
#guard test (s:=0) 0 0
end TraceChecks
