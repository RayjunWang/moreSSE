import Paper.OrbitDelay
import Paper.FormsBits

/-! # A polynomial in the order and logarithmic data height -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
variable {f : ℕ → ℝ}
open WilliamsSSE.Paper.Forms (Fits oneBit twoBit count)
variable {u v' : ℕ}

def feeBits (u d : ℕ) := (u*2+(2+u)+1)*d
def intervalBits (u d : ℕ) := 0+(1+feeBits u d+1*d+d+1*d)+1
def inverseBits (u d : ℕ) := u+((d+0+1)+(u+u*d))
def blockBits (u d : ℕ) := inverseBits u d+(1+(u+(feeBits u d+u)+1+0+1))
def recoveryBits (u d : ℕ) := 2+u+(feeBits u d+u)
def waitingBits (u d : ℕ) :=
  0+(d+(0+intervalBits u d+1))+1+d+1+(blockBits u d+d)+1+recoveryBits u d+1

theorem fee_bits (b : Fits m u) (d : ℕ) : Fits (fee m d) (feeBits u d) :=
  ((b.pow 2).add ((show Fits 4 2 from le_rfl).mul b)).pow d

theorem interval_bits (b : Fits m u) (d : ℕ) : Fits (interval m d) (intervalBits u d) :=
  oneBit.add ((((twoBit.mul (fee_bits b d)).mul (twoBit.pow d)).mul (count d)).mul (twoBit.pow d))

theorem inverse_bits (b : Fits m u) (d : ℕ) : Fits (inverseCost m d) (inverseBits u d) :=
  b.mul (((count d).add oneBit).mul (b.mul (b.pow d)))

theorem block_bits (b : Fits m u) (d : ℕ) : Fits (blocks m d) (blockBits u d) :=
  (inverse_bits b d).mul (twoBit.mul ((b.add ((fee_bits b d).mul b)).add oneBit))

theorem waiting_bits (b : Fits m u) (d : ℕ) : Fits (waiting m d) (waitingBits u d) := by
  have w := oneBit.add ((count d).mul (oneBit.add (interval_bits b d)))
  exact ((w.add (count d)).add ((block_bits b d).mul (count d))).add
    (((show Fits 4 2 from le_rfl).mul b).mul ((fee_bits b d).mul b))

theorem Controlled.polynomial (p : Controlled f l r m d)
    (t : Rising f N) (s : inspect f (l++r).length) (x : Fits m u) (y : Fits N v') :
    ∃ n, N ≤ n ∧ Fits n (waitingBits u d + (v'+0+1)) ∧ margin m ≤ f n := by
  obtain ⟨n,b,c,j⟩ := p.delay t s
  exact ⟨n,b,le_trans c ((waiting_bits x d).mul (y.add oneBit)),j⟩

end WilliamsSSE.Paper.Orbit
end
