import Paper.OrbitDenominator

/-! # Real, nonzero limiting values inherit the determinant separation bound -/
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

theorem limit_real (p : Summable (diff f)) (q : Test (companion (diff f) k))
    (s : Least (diff f) c) :
    ((value f c).re : ℂ) = value f c := by
  have x := tends p
  rw [corrected_limit x s.recurrence (denominator q s)] at x
  have b : Tendsto (complexify f) atTop (𝓝 ((value f c).re : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (finite_limit p q s)
  exact tendsto_nhds_unique b x

theorem Recorded.nonzero (p : Recorded f d w z m) (h : k ≤ d) (s : Least (diff f) c)
    (b : Summable (diff f)) (q : Test (companion (diff f) k))
    (v : 0 < (value f c).re) :
    1 ≤ minorBound (Fintype.card I) d m * (value f c).re := by
  have e : value f c ≠ 0 := by intro t;simp [t] at v
  have t := p.limit_low h s e
  have j : ‖value f c‖ = (value f c).re := by
    calc
      _ = ‖((value f c).re : ℂ)‖ := by rw [limit_real b q s]
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
  rwa [j] at t

theorem Recorded.start (p : Recorded f d w z m) :
    |f 0| ≤ size (Fintype.card I) m := by
  have e := p.scale.quotient (p.observations 0 (by omega)) p.denom p.line
  rwa [complexify,Complex.norm_real,Real.norm_eq_abs] at e

theorem Recorded.seed (p : Recorded f d w z m) (h : n ≤ d) :
    Seed (diff f) n (size (Fintype.card I) (m+m)) := by
  intro i hi
  exact (p.scale.up (Nat.le_add_right m m)).quotient (p.delta (by omega)) p.denom p.line

end WilliamsSSE.Paper.Orbit
end
