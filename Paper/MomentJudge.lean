import Paper.MomentRatio
import Paper.MomentStability
import Paper.OrbitAcceptance

/-! # The entire finite scalar test on common-denominator integer samples -/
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

def judge (d D h N e m : ℕ) (s : ℤ) (v : ℕ → ℤ) :=
  let k := rankTest d D h N e m v
  decide (¬ stableTable d D h e m k v = true ∨ ratioTest d D h e m k s v = true)

def judgeBits (d N b : ℕ) :=
  tableBits d N b + stabilityBits d N (tableBits d N b) + ratioBits d N b

theorem Observed.judge_iff (p : Observed x h D N e m f r s v') (a : x ≠ 0)
    (t : Least (diff f) (fit (diff f) (scan (diff f) N))) (y : Fits m b)
    (q : Ready (Fintype.card I) D h (judgeBits (Fintype.card I) N b)) :
    judge (Fintype.card I) D h N e m s v' = true ↔ inspect f N := by
  let d := Fintype.card I
  have c : Ready d D h (tableBits d N b + stabilityBits d N (tableBits d N b)) :=
    q.down (Nat.le_add_right _ _)
  have u := p.rank a (c.down (Nat.le_add_right _ _)) y
  have g := scan_le (diff f) N
  have v := p.stable a g t.det y (c.down (Nat.le_add_left _ _))
  have j := p.ratio a g t y (q.down (Nat.le_add_left _ _))
  unfold judge
  rw [u,decide_eq_true_eq,v,j]
  rfl

variable [DecidableEq I] {A : Matrix I I ℕ} {y : I → ℤ} {ι : J → I} {w : J → ℝ} {ρ : ℝ}

theorem reads (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) (w : J → ℝ) (ρ : ℝ) :
    let t := diff (scalarSeq A y ι w ρ)
    Least t (fit t (scan t (Fintype.card I))) := by
  let M := liftInt (Williams.PositiveDelay.ints A)
  have z : Kills (normalized ρ (eigenlist M)) (complexify (scalarSeq A y ι w ρ)) := by
    rw [conversion]
    exact cayley _ _ _ _
  have t := (delta_killed z).read.1
  rw [normalized,List.length_map,degree] at t
  exact t

end WilliamsSSE.Paper.PerronTest
end
