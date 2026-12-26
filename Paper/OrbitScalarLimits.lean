import Paper.OrbitDiverges

/-! # Exact alternative for the normalized Perron scalar -/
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


theorem limits (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (z : Least (diff f) c) (t : Rising f N) :
    (Test (companion (diff f) k) ∧ Tendsto f atTop (𝓝 (value f c).re)) ∨
    (¬ Test (companion (diff f) k) ∧ Tendsto f atTop atTop) := by
  by_cases w : Test (companion (diff f) k)
  · have j := (criterion h p s q g e z).mp w
    exact .inl ⟨w,finite_limit (sums h p q g j).of_norm w z⟩
  exact .inr ⟨w,z.diverges t w⟩

theorem inspect_limit (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (t : Rising f N) : inspect f (l++r).length ↔ PositiveLimit f :=
  (inspect_iff h p s q g e t).trans t.positive_iff.symm

end WilliamsSSE.Paper.Orbit
end
