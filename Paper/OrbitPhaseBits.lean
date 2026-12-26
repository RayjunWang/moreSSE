import Paper.OrbitCost

/-! # A polynomial for all scalar parameters, in the input data heights -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Orbit
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {m n d e a b h k c : ℕ}

def dataBits (e d a b c : ℕ) :=
  let t := (0+(d+(e+a))+1)*(2*d)+b
  let v := (0+(e+a)+1)*(2*d)
  0+(e+v+c)+1+(e+v+(d+(e+c+t)))+1

def phaseBits (d e a b : ℕ) :=
  scalarBits e d a (dataBits e d a b (e+detBits e e (a+a+1+0+1)))

theorem data_bits (e d : ℕ) (p : Fits m a) (q : Fits n b) (s : Fits h c) :
    Fits (dataCost e d m n h) (dataBits e d a b c) := by
  have r := (count e).mul p
  have t := ((oneBit.add ((count d).mul r)).pow (2*d)).mul q
  have v := (count e).mul ((oneBit.add r).pow (2*d))
  exact (oneBit.add (v.mul s)).add (v.mul ((count d).mul (((count e).mul s).mul t)))

theorem phase_bits (d e : ℕ) (p : Fits m a) (q : Fits n b) :
    Fits (phaseCost d e m n) (phaseBits d e a b) :=
  scalar_bits e d p (data_bits e d p q ((count e).mul
    (det_bits e e ((p.add p).add oneBit))))

theorem phase_two (d e m n : ℕ) : 2 ≤ phaseCost d e m n := by
  unfold phaseCost scalarCost recordedCost
  omega

theorem phase_wait (d e : ℕ) (p : Fits m a) (q : Fits n b) :
    Fits (waiting (phaseCost d e m n) d) (waitingBits (phaseBits d e a b) d) :=
  waiting_bits (phase_bits d e p q) d

end WilliamsSSE.Paper.Orbit
