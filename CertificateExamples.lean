import SSE
import Paper.BinaryCheckerPrimitive

/-! # Small executable tests of the primitive recursive certificate checker

The length-two loop uses the two directions of a rectangular step. The
last examples distinguish empty matrices from positive-order zero matrices.
-/
set_option autoImplicit false
namespace WilliamsSSE.CertificateExamples

open Checks

def two : Code := (1,[2])
def ones : Code := (2,[1,1,1,1])
def expand : Word := [(2,[1,1],[1,1])]
def contract : Word := [(1,[1,1],[1,1])]

#guard accepts (two,ones) expand
#guard accepts (ones,two) contract
#guard accepts (two,two) (expand ++ contract)
#guard !(accepts (two,ones) (expand ++ contract))
#guard !(accepts (two,ones) [(2,[1,2],[1,1])])
#guard !(accepts (two,ones) [])
#guard accepts ((0,[]),(0,[])) []
#guard !(accepts ((0,[]),(1,[0])) [])
#guard accepts ((0,[]),(1,[0])) [(1,[],[])]
#guard accepts ((1,[0]),(0,[])) [(0,[],[])]


/- The first instance has seven numeric fields after the total length.
In high-to-low order its 35 bits are 11101101101101010010100110100110000.
The decimal literals below are fixed independently of the encoder. -/
open WilliamsSSE.Paper.Machine.Bit
open BinaryChecker

#guard pack (two,ones) == 31904582960
#guard (bits (two,ones)).length == 35
#guard parse (Tapes.stream 31904582960) == some (two,ones)
#guard check (Tapes.stream 31904582960) expand
#guard check (Tapes.stream 28377458992) contract
#guard check (Tapes.stream 13849448) (expand ++ contract)
#guard !(check (Tapes.stream 31904582960) [(2,[1,2],[1,1])])
#guard !(check (Tapes.stream 31904582960) [])
#guard check (Tapes.stream 2644) []
#guard check (Tapes.stream 22108) [(1,[],[])]

-- Zero padding and ignored list suffixes normalize to the specified order.
#guard parse (bits ((1,[]),(1,[2,7]))) == some ((1,[0]),two)

-- Neither a missing first symbol nor an extra leading zero can be accepted.
#guard (parse []).isNone
#guard (parse (false :: bits (two,ones))).isNone
#guard (parse (Tapes.stream 31904582960).dropLast).isNone

-- Incorrect total length, surplus field, then an impossible first order.
#guard (parse (Tapes.stream 31904582928)).isNone
#guard (parse (Tapes.stream 186523405648)).isNone
#guard (parse (Tapes.stream 590959986531860331236425800)).isNone

end WilliamsSSE.CertificateExamples
