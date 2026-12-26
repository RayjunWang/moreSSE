import Paper.OrbitMatrix

/-! # Explicit polynomial bit bound on an integral nonnegative-iterate witness -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)
open Williams.PositiveDelay
open WilliamsSSE.Paper.Forms (oneBit twoBit threeBit count)

def exponentBits (d a b c s : ℕ) := 1+c+1+(d+((d+a+s)+b+1)+1)+1

def timeBits (d B q h a b c : ℕ) :=
  let s := waitingBits h d
  d+s+1+(q+((d+B*2)+(1+exponentBits d a b c s+2+1+(d+B)+1)))+1

def stageBits (d a b : ℕ) :=
  timeBits d (powered d (width d a) (2*d)) (2*d) (parameter d a b)
    (width d a) (inputWidth d a b) (parameter d a b)

def polynomial (d a b : ℕ) := (1+(0+(d+stageBits d a b)+1))*d

theorem exponent_bits {s W : ℕ} (d a b c : ℕ) (w : Fits W s) :
    Fits (exponent d a b c W) (exponentBits d a b c s) :=
  (twoBit.add (count c)).add ((count d).add (((count (d+a)).mul w).add (count b)))

theorem time_bits {K B h k : ℕ} (d q a b c : ℕ) (w : Fits K B) (g : Fits k h) :
    Fits (times d K q k a b c) (timeBits d B q h a b c) := by
  have y := waiting_bits g d
  have z := ((twoBit.mul (exponent_bits d a b c y)).add threeBit).add ((count d).mul w)
  exact ((count d).add y).add ((count q).mul (((count d).mul (w.pow 2)).mul z))

theorem stage_bits (d a b : ℕ) : Fits (stage d a b) (stageBits d a b) :=
  time_bits d (2*d) (width d a) (inputWidth d a b) (parameter d a b)
    (show Fits (denseBound d a) _ from le_rfl) (show Fits (2^parameter d a b) _ from le_rfl)

theorem stop_bits (d a b : ℕ) : Fits (stop d a b) (polynomial d a b) :=
  (twoBit.mul (oneBit.add ((count d).mul (stage_bits d a b)))).pow d

theorem orbit (h : Input A y a b) :
    (Screen A y ↔ ∃ t, 0 ≤ ints A ^ t *ᵥ y) ∧
    ((∃ t, 0 ≤ ints A ^ t *ᵥ y) →
      ∃ t ≤ 2^polynomial (Fintype.card I) a b, 0 ≤ ints A ^ t *ᵥ y) :=
  ⟨h.criterion,fun e => ⟨_,stop_bits _ _ _,h.deadline e⟩⟩

end WilliamsSSE.Paper.Orbit
end
