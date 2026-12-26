import Paper.OrbitExactRecovery

/-! # Crossing at the explicit index in the divergent case -/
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


def future (m i j k N : ℕ) : ℕ :=
  horizon j N (spacings m i j N) + i + 2*k*inverseCost m k*(m+fee m i*m+1)

theorem Controlled.fill (p : Controlled f l r m d) (w : Least (diff f) c) (z : k ≤ d)
    (u : ¬ Test (companion (diff f) k)) :
    2*((m:ℝ) + toll m l.length*m + 1) ≤
      mass (diff f) N (future m l.length r.length k N) := by
  let j := inverseCost m k * (2*(m+fee m l.length*m+1))
  have a : 0 < m := by have := p.two; omega
  have b : (0:ℝ) < inverseCost m k := by unfold inverseCost; positivity
  have t : (inverseCost m k : ℝ) * (2*((m:ℝ)+toll m l.length*m+1)) ≤ j := by
    simp only [j,fee,toll,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,
      Nat.cast_one]
    exact le_rfl
  have e := le_of_mul_le_mul_left (t.trans ((p.dense w z u).repeat N j)) b
  apply e.trans
  apply mono _ le_rfl
  have b' : j*k = 2*k*inverseCost m k*(m+fee m l.length*m+1) := by unfold j; ring
  unfold future
  omega

theorem Controlled.divergent_time (p : Controlled f l r m d) (w : Least (diff f) c)
    (z : k ≤ d) (u : ¬ Test (companion (diff f) k)) (t : Rising f N) :
    1 ≤ f (N + future m l.length r.length k N) := by
  have h := p.fill (N:=N) w z u
  have a := p.past (N:=N) (n:=future m l.length r.length k N) (Nat.le_add_right _ _)
  linarith only [p.start,h,a,t.total le_rfl (future m l.length r.length k N)]

end WilliamsSSE.Paper.Orbit
end
