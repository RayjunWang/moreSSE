import Paper.PerronDot
import Paper.MomentJudge
import Paper.OrbitResidue

/-! # Clearing the denominator of every normalized scalar observation -/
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

def scaleInt (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (L : ℕ) :=
  u^L * (sample A u h).det^2

def scaleReal (A : Matrix I I ℕ) (r : ℝ) (L : ℕ) := r^L * gain A r

def scaleSize (d D m n L : ℕ) :=
  (d+2) * ((d+2)*D)^L * (rowHeight d D m + dotHeight d D m n)

def scalarData (A : Matrix I I ℕ) (h : ℕ) (u : ℤ) (B : Matrix J J ℕ) (z : J → ℤ)
    (ι : I → J) (L n : ℕ) : ℤ :=
  u^(L-n) * (weighted A u h ⬝ᵥ (shifted B z n ∘ ι)) * h^n

theorem approx_gain (g : Approx (line x) h D r u 1 D) (v : ∀ i j, A i j ≤ m) :
    Approx (line x) h D (gain A r) ((sample A u h).det^2) (2*Fintype.card I)
      (rowHeight (Fintype.card I) D m) := by
  rw [gain,Complex.ofReal_pow,two_mul]
  exact (approx_det g v).square

theorem approx_scale (g : Approx (line x) h D r u 1 D) (v : ∀ i j, A i j ≤ m)
    (n L : ℕ) :
    Approx (line x) h D (scaleReal A r L) (scaleInt A h u L) (L+2*Fintype.card I)
      (scaleSize (Fintype.card I) D m n L) := by
  have f := g.pow L
  rw [one_mul] at f
  rw [scaleInt,scaleReal,Complex.ofReal_mul,Complex.ofReal_pow]
  exact f.mul ((approx_gain g v).up (Nat.le_add_right _ _))

theorem scale_ne (p : Normal A r w x i) (v : ∀ i j, 0 < (A^q) i j) (L : ℕ) :
    (scaleReal A r L : ℂ) ≠ 0 := by
  have j : 0 < scaleReal A r L := mul_pos
    (pow_pos (zero_lt_one.trans_le p.weight.rate) _) (gain_pos p v)
  exact_mod_cast j.ne'

end WilliamsSSE.Paper.PerronTest
end
