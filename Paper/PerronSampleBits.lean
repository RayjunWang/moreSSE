import Paper.PerronInput

/-! # Polynomial degree and precision parameters for the scalar test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}
  {B : Matrix J J ℕ} {ι : I → J} {z : J → ℤ} {L N c : ℕ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)

def scaleBits (d a b L : ℕ) :=
  d+2+(d+2+radBits d a)*L+(weightBits d a+dotBits d a b+1)

theorem weight_bits (d : ℕ) (y : Fits m a) :
    Fits (rowHeight d (radius d m) m) (weightBits d a) := by
  have g : Fits (coHeight d (radius d m) m) (coBits d a) :=
    det_bits _ _ (((rad_bits d y).add y).add oneBit)
  exact ((count (d+2)).mul g).mul g

theorem scale_bits (d L : ℕ) (y : Fits m a) (v : Fits n b) :
    Fits (scaleSize d (radius d m) m n L) (scaleBits d a b L) :=
  ((count (d+2)).mul (((count (d+2)).mul (rad_bits d y)).pow L)).mul
    ((weight_bits d y).add (dot_bits d y v))

def sampleBits (d N a b c : ℕ) := scaleBits d c (rangeCost N a b (2*N)) (2*N)
def sampleSize (d N a b c : ℕ) :=
  scaleSize d (radius d (2^c)) (2^c) (2^rangeCost N a b (2*N)) (2*N)

theorem sample_bits (d N a b c : ℕ) : Fits (sampleSize d N a b c) (sampleBits d N a b c) :=
  scale_bits d _ (show Fits (2^c) c from le_rfl)
    (show Fits (2^rangeCost N a b (2*N)) (rangeCost N a b (2*N)) from le_rfl)

def steps (d N a b c : ℕ) := precision d (radBits d c) (judgeBits d N (sampleBits d N a b c))

def scalarTest (A : Matrix I I ℕ) (B : Matrix J J ℕ) (z : J → ℤ) (ι : I → J) (a b c : ℕ) :=
  let d := Fintype.card I
  let N := Fintype.card J
  let D := radius d (2^c)
  let k := steps d N a b c
  let u := bisect A D k
  judge d D (2^k) N (2*N+2*d) (sampleSize d N a b c) (scaleInt A (2^k) u (2*N))
    (scalarData A (2^k) u B z ι (2*N))

theorem scalar_test (p : Normal A r w x i) (v : ∀ i j, A i j ≤ 2^c) (y : ∀ i j, 0 < (A^q) i j)
    (ι : I → J) (a' : ∀ i j, B i j ≤ 2^a) (b' : ∀ i, (z i).natAbs ≤ 2^b) :
    scalarTest A B z ι a b c = true ↔ inspect (scalarSeq B z ι w r) (Fintype.card J) := by
  let k := steps (Fintype.card I) (Fintype.card J) a b c
  have t := samples p (approximation p v k) v y ι a' b'
  exact t.judge_iff (line_ne p) (reads B z ι w r) (sample_bits _ _ a b c)
    (ready _ _ (rad_bits _ (show Fits (2^c) c from le_rfl)))

end WilliamsSSE.Paper.PerronTest
end
