import Paper.FramedNode

/-!
# Equality of the interactions on each random tape
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
def run : (n : ℕ) → (Fin n → Coins p) → Memory p A → Memory p A
  | 0,_,m => m
  | n+1,t,m => run n (fun i => t i.succ) (tick V P G x m (t 0))

theorem run_eq (n : ℕ) (t : Fin n → Coins p) (m : Memory p A) :
    run V P G x n t m = (plan V).interact P G x n t m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [run,tick_eq,Plan.interact]
    cases (plan V).step m <;> exact ih _ _

theorem run_law (n : ℕ) (m : Memory p A) (T : Memory p A → ℚ) :
    avg (fun t => T (run V P G x n t m)) = (plan V).real P G x T n m := by
  simp only [run_eq,Plan.interact_law]

theorem sequential_gap [Fintype A] (hx : F p P x = 0) (a : A)
    (T : Memory p A → ℚ) (ht : test T) (f : ℚ) (hf : 0 ≤ f ∧ f ≤ 1) (s : ℕ) :
    |avg (fun t => T (run V P G x (s*p.rounds) t (restart p a))) -
      avg (fun u => payoff T f
        ((plan V).learn P G p.rounds (s*p.rounds) u (restart p a)))| ≤
      s*(p.rounds : ℚ)*(3/4 : ℚ)^p.rounds +
        2*s*(p.rounds : ℚ)^2*(plan V).epsilon P G x T f p.rounds (s*p.rounds) := by
  rw [run_law,Plan.learn_law]
  exact (plan V).simulation_gap P G x hx T ht f hf s (restart p a)

end SSEID.Protocol.Wire.Framed
end
