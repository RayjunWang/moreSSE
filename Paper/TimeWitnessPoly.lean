import Paper.TimeWitnessExponent

/-! # Polynomial size for both parameters of a positive lag -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

open PosLag

def budget (r : ℕ) :=
  let t := frontBits r r r
  (forwardBits r r r t + 1) + (lengthBits r r r r t + 1)

theorem cost : Costed budget := by
  unfold budget forwardBits lengthBits lag numeratorBits Pivot.inverseBits right frontBits
  repeat' first | exact Costed.index | apply Costed.const |
    apply Orbit.polynomial_polynomial | apply Costed.add | apply Costed.mul

theorem dominated (c : m ≤ r) (e : n ≤ r) :
    let t := frontBits n r r
    (forwardBits m n r t + 1) + (lengthBits m n r r t + 1) ≤ budget r := by
  unfold budget forwardBits lengthBits lag numeratorBits Pivot.inverseBits right frontBits
  dsimp only
  gcongr

end WilliamsSSE.Paper.Fast.Witness
end
