import Paper.PerronWeighted

/-! # Determining the sign of the Perron row on a given integral column -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}
open WilliamsSSE.Paper.Forms (Fits count oneBit)

def coBits (d a : ℕ) := detBits (d+2) d (radBits d a+a+1+0+1)
def weightBits (d a : ℕ) := d+2+coBits d a+coBits d a
def dotBits (d a b : ℕ) := d+(d+2+weightBits d a+b)

theorem dot_bits (d : ℕ) (v : Fits m a) (c : Fits n b) :
    Fits (dotHeight d (radius d m) m n) (dotBits d a b) := by
  have g : Fits (coHeight d (radius d m) m) (coBits d a) :=
    det_bits _ _ (((rad_bits d v).add v).add oneBit)
  have w := ((count (d+2)).mul g).mul g
  exact (count d).mul (((count (d+2)).mul w).mul c)

def comparisons (d a b : ℕ) := precision d (radBits d a) (dotBits d a b)

def dotTest (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) :=
  let d := Fintype.card I
  let k := comparisons d a b
  let D := radius d (2^a)
  let h := 2^k
  isPositive h D (2*d) (dotHeight d D (2^a) (2^b)) (weighted A (bisect A D k) h ⬝ᵥ y)

theorem dot_test (p : Normal A r w x i) (s : ∀ i j, 0 < (A^q) i j) (v : ∀ i j, A i j ≤ 2^a)
    (c : ∀ j, (y' j).natAbs ≤ 2^b) :
    dotTest A y' a b = true ↔ 0 < w ⬝ᵥ (fun j => (y' j:ℝ)) := by
  have g := approximation p v (comparisons (Fintype.card I) a b)
  have t := (approx_dot p g v c).decide_sign (line_ne p)
    (rad_bits _ (show Fits (2^a) a from le_rfl))
    (dot_bits _ (show Fits (2^a) a from le_rfl) (show Fits (2^b) b from le_rfl))
  exact t.1.trans (by rw [Complex.ofReal_re,mul_pos_iff_of_pos_left (gain_pos p s)])

end WilliamsSSE.Paper.PerronTest
end
