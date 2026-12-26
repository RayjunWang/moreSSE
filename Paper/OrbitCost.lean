import Paper.OrbitPhase
import Paper.OrbitBits

/-! # Polynomial bit length for the eigenline and tensor estimates -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Orbit
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {m n d e a b h k c : ℕ}

def radBits (d a : ℕ) := 0+(d+a)+1
def rangeBits (d a : ℕ) := radBits d a*d + radBits d a
def detBits (e d a : ℕ) := d*d+(e+a)*d
def recordBits (e d a : ℕ) :=
  1+rangeBits e a+1+rangeBits e (a+a+1)+1+rangeBits e (detBits e (d+1) (a+a+1))+1
def specBits (e d a : ℕ) :=
  let u := (e*e)*(d*d)
  2 + radBits u (a+a+(a+a)+1)*u + radBits e a*2
def scalarBits (e d a b : ℕ) := recordBits e d b + specBits e d a+1+radBits d a+1

theorem rad_bits (d : ℕ) (h : Fits m a) : Fits (radius d m) (radBits d a) :=
  oneBit.add ((count d).mul h)

theorem range_bits (d : ℕ) (h : Fits m a) : Fits (size d m) (rangeBits d a) :=
  ((rad_bits d h).pow d).mul (rad_bits d h)

theorem det_bits (e d : ℕ) (h : Fits m a) : Fits (detCost e d m) (detBits e d a) := by
  have j : Fits d.factorial (d*d) := le_trans d.factorial_le_pow ((count d).pow d)
  exact j.mul (((count e).mul h).pow d)

theorem record_bits (e d : ℕ) (h : Fits m a) :
    Fits (recordedCost e d m) (recordBits e d a) :=
  ((twoBit.add (range_bits e h)).add (range_bits e (h.add h))).add
    (range_bits e (det_bits e (d+1) (h.add h)))

theorem spec_bits (e d : ℕ) (h : Fits m a) : Fits (smallCost e d m) (specBits e d a) := by
  let u := (e*e)*(d*d)
  have w := (h.mul h).add (h.mul h)
  exact ((show Fits 4 2 from le_rfl).mul ((rad_bits u w).pow u)).mul ((rad_bits e h).pow 2)

theorem scalar_bits (e d : ℕ) (p : Fits m a) (q : Fits n b) :
    Fits (scalarCost e d m n) (scalarBits e d a b) :=
  ((record_bits e d q).add (spec_bits e d p)).add (rad_bits d p)

end WilliamsSSE.Paper.Orbit
