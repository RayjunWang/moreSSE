import Paper.OrbitRealValue
import Paper.OrbitDelay

/-! # Combining the height and spectral bounds for the scalar test -/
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

def recordedCost (n d m : ℕ) := 2 + size n m + size n (m+m) + minorBound n d m

theorem Recorded.control (p : Recorded f d w z m) (t : (l++r).length ≤ d)
    (h : recordedCost (Fintype.card I) d m ≤ n) (u : Small n l) (v : Large r)
    (j : ∀ a ∈ r, ‖a‖ ≤ n) (e : Kills (l++r) (diff f)) : Controlled f l r n d := by
  unfold recordedCost at h
  have b : 2 ≤ n := by omega
  have a : (minorBound (Fintype.card I) d m:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have o : (size (Fintype.card I) (m+m):ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have g : Seed (diff f) l.length n :=
    fun i hi => (p.seed (show l.length ≤ d by rw [List.length_append] at t;omega) i hi).trans o
  have q := p.scale.up (Nat.le_add_right m m)
  refine ⟨b,t,u,v,j,p.start.trans (Nat.cast_le.mpr (by omega)),g,e,?_,?_,?_⟩
  · intro k hk i j
    have f' := adj_size (p.core hk) q (n:=d+1) (by simp;omega) p.one p.denom p.line i j
    exact f'.trans a
  · intro k hk b'
    have f' := det_small (p.core hk) q (n:=d+1) (by simp;omega) p.one p.denom p.line b'
    exact f'.trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  intro k hk c s q' g'
  have nb : (2:ℝ) ≤ n := by exact_mod_cast b
  have z' := (criterion nb u v (by positivity) g e s).mp q'
  have d' := (sums nb u (by positivity) g z').of_norm
  exact (p.nonzero hk s d' q' g').trans (mul_le_mul_of_nonneg_right a g'.le)

end WilliamsSSE.Paper.Orbit
end
