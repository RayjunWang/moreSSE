import Paper.OrbitScaled
import Paper.OrbitBorder

/-! # One denominator for the first 2d+1 observations -/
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
variable {I J : Type} [Fintype I] [Fintype J] {w : I → ℂ} {z : ℂ}

structure Recorded (f : ℕ → ℝ) (d : ℕ) (w : I → ℂ) (z : ℂ) (m : ℕ) : Prop where
  line : w ≠ 0
  denom : z ≠ 0
  positive : 1 ≤ m
  scale : Rep w z m
  observations : ∀ i ≤ 2*d, Rep w (z * complexify f i) m

def minorCost (n d m : ℕ) := detCost n (d+1) (m+m)
def minorBound (n d m : ℕ) := size n (minorCost n d m)

theorem Recorded.one (p : Recorded f d w z m) : 1 ≤ Fintype.card I * (m+m) := by
  obtain ⟨i,_⟩ := Function.ne_iff.mp p.line
  have h : Nonempty I := ⟨i⟩
  exact Nat.mul_pos Fintype.card_pos (Nat.add_pos_left p.positive m)

theorem Recorded.delta (p : Recorded f d w z m) (h : i < 2*d) :
    Rep w (z * diff f i) (m+m) := by
  rw [difference,mul_sub]
  exact (p.observations _ h).sub (p.observations _ h.le)

theorem Recorded.core (p : Recorded f d w z m) (h : k ≤ d) (i j : Fin k) :
    Rep w (z * hankel (diff f) k i j) (m+m) :=
  p.delta (i:=i.val+j.val) (by omega)

theorem Recorded.outer (p : Recorded f d w z m) (h : k ≤ d) {y : Seq}
    (g : ∀ i ≤ k, Rep w (z * y i) m) :
    Rep w (z^(k+1) * (widen (diff f) k y).det) (minorCost (Fintype.card I) d m) := by
  have a : Fintype.card (Fin k ⊕ Fin 1) = k+1 := by simp
  have b : Rep w (z^Fintype.card (Fin k ⊕ Fin 1) * (widen (diff f) k y).det)
      (detCost (Fintype.card I) (Fintype.card (Fin k ⊕ Fin 1)) (m+m)) := by
    apply det_scaled
    rintro (i|i) (j|j)
    · exact p.core h i j
    · exact p.delta (i:=k+i.val) (by omega)
    · exact (g j.val j.isLt.le).up (by omega)
    exact (g k le_rfl).up (by omega)
  rw [a] at b
  exact b.up (detCost_mono (by omega : k+1 ≤ d+1) p.one)

theorem Recorded.limit_low (p : Recorded f d w z m) (h : k ≤ d)
    (s : Least (diff f) c) (g : value f c ≠ 0) :
    1 ≤ minorBound (Fintype.card I) d m * ‖value f c‖ := by
  have v := p.outer h (y:=complexify f) (fun i t => p.observations i (by omega))
  have j := p.outer h (y:=fun _ => 1) (fun i _ => by rw [mul_one]; exact p.scale)
  have t : value f c = (z^(k+1)*numerator f k)/(z^(k+1)*divider f k) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ p.denom),s.limit_quotient]
  rw [t] at g ⊢
  exact ratio_low j v p.line g

end WilliamsSSE.Paper.Orbit
end
