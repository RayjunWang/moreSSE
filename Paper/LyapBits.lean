import Paper.LyapTest
import Paper.PerronApproxBits

/-! # One precision for every leading minor and every possible rank -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)
variable {l N M K E B : ℕ}

def Ready (d D h b : ℕ) := ∀ m, Fits m b → threshold d D m < h

theorem ready (d b : ℕ) (v : Fits D a) : Ready d D (2^precision d a b) b :=
  fun _ p => sufficient d v p

theorem enlarge_bits (p : Fits m b) (q : b ≤ a) : Fits m a :=
  le_trans p (Nat.pow_le_pow_right (by decide) q)

theorem Ready.down (p : Ready d D h b) (c : a ≤ b) : Ready d D h a :=
  fun _ q => p _ (enlarge_bits q c)

theorem det_upper (d : ℕ) (p : Fits m b) (v : k ≤ N) :
    Fits (detCost d k m) (detBits d N b) :=
  enlarge_bits (det_bits d k p) (by unfold detBits;gcongr)

def multBits (d b : ℕ) := d+2+b+b
def linBits (d b : ℕ) := multBits d b+multBits d b+1
def opBits (d N b : ℕ) := detBits (d+2) (N*N) (linBits d b)
def solBits (d N b : ℕ) := multBits d (opBits d N b)
def leadBits (d N b : ℕ) := detBits (d+2) N (solBits d N b)
def stabilityBits (d N b : ℕ) := opBits d N b + leadBits d N b

theorem mult_bits (d : ℕ) (p : Fits m b) : Fits (multCost d m) (multBits d b) :=
  ((count (d+2)).mul p).mul p

theorem op_bits (d : ℕ) (p : Fits m b) (v : k ≤ N) : Fits (opCost d k m) (opBits d N b) :=
  det_upper (d+2) ((mult_bits d p).add (mult_bits d p)) (Nat.mul_le_mul v v)

theorem lead_bits (d : ℕ) (p : Fits m b) (v : k ≤ N) (w : n ≤ k) :
    Fits (leadCost d k m n) (leadBits d N b) :=
  det_upper (d+2) (mult_bits d (op_bits d p v)) (w.trans v)

theorem adequate (q : Ready d D h (stabilityBits d N b)) (p : Fits m b) (v : k ≤ N) :
    Adequate d D h k m :=
  ⟨q.down (Nat.le_add_right _ _) _ (op_bits d p v),
   fun _ w => q.down (Nat.le_add_left _ _) _ (lead_bits d p v w)⟩

end WilliamsSSE.Paper.PerronTest
end
