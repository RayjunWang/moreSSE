import Paper.PosLagTest

/-! # Polynomial bit bounds for the delay and the lag at once -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}
open WilliamsSSE.Paper.Forms (Fits count)

def forwardBits (m n a t : ℕ) := n+Orbit.polynomial m a t+1
def lengthBits (m n a b t : ℕ) :=
  Orbit.polynomial m a t + Orbit.polynomial n b (numeratorBits m n t a b) +
    1 + lag m n t + 1

theorem forward_size (m n a t : ℕ) : Fits (forward m n a t) (forwardBits m n a t) :=
  (count n).add (Orbit.stop_bits m a t)

theorem length_size (m n a b t : ℕ) : Fits (length m n a b t) (lengthBits m n a b t) :=
  ((Orbit.stop_bits m a t).add (Orbit.stop_bits n b (numeratorBits m n t a b))).add
    (count (lag m n t))

theorem bounded (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B))
    (h : Pivot.Small r R) :
    let t := frontBits n b r
    Possible A B R ↔
      ∃ u ≤ 2^forwardBits m n a t, ∃ l ≤ 2^lengthBits m n a b t, 0 < l ∧ At A B R u l := by
  constructor
  · intro s
    exact ⟨_,forward_size ..,_,length_size ..,length_pos ..,designated f g (front_small g h) s⟩
  rintro ⟨_,_,_,_,v,w⟩
  exact ⟨_,_,v,w⟩

end WilliamsSSE.Paper.PosLag
