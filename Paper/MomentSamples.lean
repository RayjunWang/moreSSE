import Paper.LyapBits
import Paper.OrbitBorder

/-! # Hankel tables starting at offsets zero and one -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e a b d : ℕ} {z w : ℂ} {u v : ℤ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)
variable {l N M K E B : ℕ}
variable {f : ℕ → ℝ} {v' : ℕ → ℤ} {r : ℂ} {s : ℤ}
  {Z W : Sq k} {P Q : Square k ℤ}

structure Observed (x : I → ℂ) (h D N e m : ℕ) (f : ℕ → ℝ) (r : ℂ) (s : ℤ)
    (v : ℕ → ℤ) : Prop where
  nz : r ≠ 0
  scale : Approx x h D r s e m
  entry : ∀ i ≤ 2*N, Approx x h D (r * complexify f i) (v i) e m

def stepDiff (v : ℕ → ℤ) (i : ℕ) := v (i+1) - v i
def table (v : ℕ → ℤ) (l k : ℕ) : Square k ℤ :=
  of fun i j => stepDiff v (l+(i.val+j.val))

theorem Observed.difference (p : Observed x h D N e m f r s v') (i : ℕ) (b : i < 2*N) :
    Approx x h D (r * diff f i) (stepDiff v' i) e (m+m) := by
  rw [diff,Complex.ofReal_sub,mul_sub]
  exact (p.entry (i+1) b).sub (p.entry i b.le)

theorem Observed.first (p : Observed x h D N e m f r s v') (g : k ≤ N) (i j : Fin k) :
    Approx x h D ((r • hankel (diff f) k) i j) (table v' 0 k i j) e (m+m) := by
  rw [table,of_apply,zero_add]
  exact p.difference _ (by omega)

theorem Observed.shift (p : Observed x h D N e m f r s v') (g : k ≤ N) (i j : Fin k) :
    Approx x h D ((r • hankel (fun l => diff f (1+l)) k) i j) (table v' 1 k i j) e (m+m) :=
  p.difference _ (by omega)

def tableCost (d k m : ℕ) := detCost (d+2) k (m+m)
def tableBits (d N b : ℕ) := detBits (d+2) N (b+b+1)

theorem table_bits (d : ℕ) (y : Fits m b) (g : k ≤ N) :
    Fits (tableCost d k m) (tableBits d N b) :=
  det_upper (d+2) (y.add y) g

theorem Observed.minor (p : Observed x h D N e m f r s v') (g : k ≤ N) :
    Approx x h D (r • hankel (diff f) k).det (table v' 0 k).det (e*k)
      (tableCost (Fintype.card I) k m) := by
  simpa only [Fintype.card_fin,tableCost] using Approx.det p.scale.pos (p.first g)

end WilliamsSSE.Paper.PerronTest
end
