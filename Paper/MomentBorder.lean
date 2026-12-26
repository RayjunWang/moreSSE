import Paper.MomentSamples

/-! # A common scale for both bordered Hankel determinants -/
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

def border (v : ℕ → ℤ) (k : ℕ) (u : ℕ → ℤ) :
    Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℤ :=
  fromBlocks (table v 0 k) (of fun i _ => stepDiff v (k+i.val))
    (of fun _ j => u j.val) (of fun _ _ => u k)

theorem Observed.border_entry (p : Observed x h D N e m f r s v') (g : k ≤ N)
    {y : Seq} {c : ℕ → ℤ} (w : ∀ i ≤ k, Approx x h D (r * y i) (c i) e m)
    (i j : Fin k ⊕ Fin 1) :
    Approx x h D ((r • widen (diff f) k y) i j) (border v' k c i j) e (m+m) := by
  rcases i with i|i <;> rcases j with j|j
  · exact p.first g i j
  · exact p.difference (k+i.val) (by omega)
  · exact (w j.val j.isLt.le).up (Nat.le_add_right _ _)
  exact (w k le_rfl).up (Nat.le_add_right _ _)

theorem Observed.border_det (p : Observed x h D N e m f r s v') (g : k ≤ N)
    {y : Seq} {c : ℕ → ℤ} (w : ∀ i ≤ k, Approx x h D (r * y i) (c i) e m) :
    Approx x h D (r^(k+1) * (widen (diff f) k y).det) (border v' k c).det
      (e*(k+1)) (tableCost (Fintype.card I) (k+1) m) := by
  simpa only [Matrix.det_smul,Fintype.card_sum,Fintype.card_fin,tableCost] using
    Approx.det p.scale.pos (p.border_entry g w)

end WilliamsSSE.Paper.PerronTest
end
