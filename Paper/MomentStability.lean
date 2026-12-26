import Paper.MomentRank

/-! # Running the stability test without algebraic-number inputs -/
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

theorem Observed.companion_approx (p : Observed x h D N e m f r s v') (g : k ≤ N)
    (t : (hankel (diff f) k).det ≠ 0) (i j : Fin k) :
    Approx x h D (((r • hankel (diff f) k).det • companion (diff f) k) i j)
      (advance v' k i j) (e*k) (tableCost (Fintype.card I) k m) := by
  rw [← cleared_companion _ _ _ t]
  exact transfer_approx p.scale.pos (p.first g) (p.shift g) i j

def stableTable (d D h e m k : ℕ) (v : ℕ → ℤ) :=
  stability d D h (e*k) (tableCost d k m) (table v 0 k).det (advance v k)

theorem Observed.stable (p : Observed x h D N e m f r s v') (a : x ≠ 0) (g : k ≤ N)
    (t : (hankel (diff f) k).det ≠ 0) (y : Fits m b)
    (q : Ready (Fintype.card I) D h (stabilityBits (Fintype.card I) N
      (tableBits (Fintype.card I) N b))) :
    stableTable (Fintype.card I) D h e m k v' = true ↔ Test (companion (diff f) k) := by
  have z : (r • hankel (diff f) k).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ p.nz) t
  exact stability_iff (p.minor g) (p.companion_approx g t) z rfl a
    (adequate q (table_bits _ y g) g)

end WilliamsSSE.Paper.PerronTest
end
