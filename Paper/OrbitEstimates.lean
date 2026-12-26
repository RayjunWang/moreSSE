import Paper.OrbitSizes

/-! # The numerical inputs required for the two delay estimates -/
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

structure Controlled (f : ℕ → ℝ) (l r : List ℂ) (m d : ℕ) : Prop where
  two : 2 ≤ m
  size : (l++r).length ≤ d
  small : Small m l
  large : Large r
  bounded : ∀ a ∈ r, ‖a‖ ≤ m
  start : |f 0| ≤ m
  seed : Seed (diff f) l.length m
  stops : Kills (l++r) (diff f)
  adj : ∀ k ≤ d, ∀ i j, ‖(hankel (diff f) k).adjugate i j‖ ≤ m
  det : ∀ k ≤ d, (hankel (diff f) k).det ≠ 0 → 1 ≤ m * ‖(hankel (diff f) k).det‖
  separated : ∀ k ≤ d, ∀ c : Col k, Least (diff f) c → Test (companion (diff f) k) →
    0 < (value f c).re → 1 ≤ m * (value f c).re

theorem Controlled.left (p : Controlled f l r m d) : l.length ≤ d := by
  have t := p.size
  rw [List.length_append] at t
  omega

theorem Controlled.right (p : Controlled f l r m d) : r.length ≤ d := by
  have t := p.size
  rw [List.length_append] at t
  omega

theorem Controlled.mreal (p : Controlled f l r m d) : (2:ℝ) ≤ m := by exact_mod_cast p.two

theorem Controlled.wall (p : Controlled f l r m d) (w : Least (diff f) c)
    (z : k ≤ d) (u : ¬ Test (companion (diff f) k)) :
    Persistent (diff f) k (inverseCost m d) := by
  rcases alternative w.recurrence p.stops p.large with t|⟨a,e,b⟩
  · exact (u ((criterion p.mreal p.small p.large (by positivity) p.seed p.stops w).mpr t)).elim
  have j := persistent w.recurrence b (p.large a e) (p.bounded a e)
    (p.adj k z) (by positivity : (0:ℝ) ≤ m) (p.det k z w.det)
  intro i
  refine (j i).trans (mul_le_mul_of_nonneg_right ?_ (nonneg ..))
  simp only [inverseCost,Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have v : (1:ℝ) ≤ m := by linarith only [p.mreal]
  exact mul_le_mul (Nat.cast_le.mpr (by omega))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v z) (by positivity))
    (by positivity) (by positivity)

theorem Controlled.cost (p : Controlled f l r m d) :
    inverseCost m d * (2*(|f 0|+toll m l.length*m+1)) ≤ (blocks m d : ℝ) := by
  rw [blocks,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  have t := mul_le_mul_of_nonneg_right (fee_ge p.two p.left) (Nat.cast_nonneg (α:=ℝ) m)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add p.start t) le_rfl) (by norm_num)) (by positivity)

end WilliamsSSE.Paper.Orbit
end
