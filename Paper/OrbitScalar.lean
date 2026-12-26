import Paper.OrbitLimit

/-! # The exact scalar test, including the zero span -/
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

theorem bounded_sums (h : Rising f N) (p : ∀ n ≥ N, f n ≤ B) :
    Summable (diff f) := by
  apply Summable.of_norm
  apply summable_of_sum_range_le (c:=mass (diff f) 0 N+(B-f N)) (fun i => norm_nonneg _)
  intro n
  have z := mono (diff f) (i:=0) (j:=0) (m:=n) (n:=N+n) le_rfl (by omega)
  rw [add,zero_add,h.total le_rfl] at z
  have t : f (N+n)-f N ≤ B-f N := sub_le_sub (p _ (by omega)) le_rfl
  have w := z.trans (add_le_add le_rfl t)
  simpa only [mass,zero_add] using w

def Pass (f : ℕ → ℝ) (c : Col k) :=
  ¬ Test (companion (diff f) k) ∨ 0 < (value f c).re

theorem scalar (h : 2 ≤ K) (p : Small K l) (s : Large r)
    (q : 0 ≤ A) (g : Seed (diff f) l.length A) (e : Kills (l++r) (diff f))
    (z : Least (diff f) c) (t : Rising f N) :
    Pass f c ↔ ∃ n ≥ N, 0 < f n := by
  constructor
  · intro u
    by_contra! b
    have d := bounded_sums t b
    have w := (z.vanishes d.tendsto_atTop_zero).test
    have a := u.resolve_left (not_not.mpr w)
    exact a.not_ge (le_of_tendsto (finite_limit d w z)
      ((eventually_ge_atTop N).mono b))
  rintro ⟨n,b,v⟩
  by_cases w : Test (companion (diff f) k)
  · have j := (criterion h p s q g e z).mp w
    have a := finite_limit (sums h p q g j).of_norm w z
    exact .inr (v.trans_le (dominated t a b))
  exact .inl w

end WilliamsSSE.Paper.Orbit
end
