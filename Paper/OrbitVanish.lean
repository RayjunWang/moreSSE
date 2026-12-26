import Paper.OrbitCompanion
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Decay of the companion on all initial data -/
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

theorem sums (h : 2 ≤ K) (p : Small K l) (q : 0 ≤ A)
    (g : Seed x l.length A) (e : Kills l x) : Summable fun i => ‖x i‖ := by
  apply summable_of_sum_range_le (c:=toll K l.length*A) (fun i => norm_nonneg _)
  intro n
  have t := unweighted h p q g n
  have w : mass (apply l x) 0 n = 0 := by simp [mass,e _]
  rw [w,add_zero] at t
  simpa only [mass,zero_add] using t

theorem combine_zero (s : Tendsto x atTop (𝓝 0)) (v : Col k) :
    Tendsto (combo x v) atTop (𝓝 0) := by
  have h (i : Fin k) (_ : i ∈ univ) :
      Tendsto (fun m => x (m+i.val)*v i) atTop (𝓝 0) := by
    simpa using (s.comp (tendsto_add_atTop_nat i.val)).mul_const (v i)
  have e := tendsto_finsetSum univ h
  rw [sum_const_zero] at e
  exact e

theorem slice_zero (s : Tendsto x atTop (𝓝 0)) (k : ℕ) :
    Tendsto (slice x k) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact s.comp (tendsto_add_atTop_nat i.val)

def Vanishes (T : Sq k) := ∀ v : Col k, Tendsto (fun m : ℕ => T^m *ᵥ v) atTop (𝓝 0)

theorem Least.vanishes (p : Least x c) (s : Tendsto x atTop (𝓝 0)) :
    Vanishes (companion x k) := by
  intro v
  have e (m : ℕ) : (companion x k)^m *ᵥ v = slice (combo x (coordinates x v)) k m := by
    simpa only [p.window] using p.iterate (p.recurrence.combine (coordinates x v)) m
  simp_rw [e]
  exact slice_zero (combine_zero s _) _

end WilliamsSSE.Paper.Orbit
end
