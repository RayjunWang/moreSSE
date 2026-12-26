import Paper.FramedTrial

/-!
# The simulation bound for the framed experiment
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p)
def simulate (cap : ℕ) :
    (n : ℕ) → (Fin n → Batch p cap) → Memory p A → Option (Memory p A)
  | 0,_,m => some m
  | n+1,t,m =>
    let rest := simulate cap n (fun i => t i.succ)
    match available V m with
    | none => rest (idle V m)
    | some D => (retry V P G m D cap (t 0)).bind rest

theorem simulate_eq (cap n : ℕ) (t : Fin n → Batch p cap) (m : Memory p A) :
    simulate V P G cap n t m = (plan V).learn P G cap n t m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [simulate,Plan.learn]
    have e : simulate V P G cap n (fun i => t i.succ) =
        (plan V).learn P G cap n (fun i => t i.succ) := funext (ih _)
    rw [e]
    simp only [plan,retry_eq]
    cases available V m <;> rfl

theorem simulation_gap [Fintype A] (x : Share p) (hx : F p P x = 0) (a : A)
    (T : Memory p A → ℚ) (ht : test T) (f : ℚ) (hf : 0 ≤ f ∧ f ≤ 1) (s : ℕ) :
    |avg (fun t => T (run V P G x (s*p.rounds) t (restart p a))) -
      avg (fun u => payoff T f
        (simulate V P G p.rounds (s*p.rounds) u (restart p a)))| ≤
      s*(p.rounds : ℚ)*(3/4 : ℚ)^p.rounds +
        2*s*(p.rounds : ℚ)^2*(plan V).epsilon P G x T f p.rounds (s*p.rounds) := by
  simp only [simulate_eq]
  exact sequential_gap V P G x hx a T ht f hf s

end SSEID.Protocol.Wire.Framed
end
