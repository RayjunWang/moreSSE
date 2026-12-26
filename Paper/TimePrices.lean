import Paper.TimeHeights

/-! # Costs and degrees of Lyapunov matrix tests -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest

theorem Brief.multCost {d m : X → ℕ} (p : Brief Γ d) (q : Can Γ m) :
    Can Γ (fun x => PerronTest.multCost (d x) (m x)) :=
  ((p.can.add (.lit 2)).mul q).mul q

theorem Brief.linCost {d m : X → ℕ} (p : Brief Γ d) (q : Can Γ m) :
    Can Γ (fun x => PerronTest.linCost (d x) (m x)) :=
  (p.multCost q).add (p.multCost q)

theorem Brief.opDegree {e k : X → ℕ} (p : Brief Γ e) (q : Brief Γ k) :
    Brief Γ (fun x => PerronTest.opDegree (e x) (k x)) :=
  (p.add p).mul (q.mul q)

theorem Brief.solDegree {e k : X → ℕ} (p : Brief Γ e) (q : Brief Γ k) :
    Brief Γ (fun x => PerronTest.solDegree (e x) (k x)) :=
  (p.opDegree q).add (p.opDegree q)

theorem Brief.opCost {d k m : X → ℕ} (p : Brief Γ d) (q : Brief Γ k) (r : Can Γ m) :
    Can Γ (fun x => PerronTest.opCost (d x) (k x) (m x)) :=
  (p.add (.lit 2)).detCost (q.mul q) (p.linCost r)

theorem Brief.solCost {d k m : X → ℕ} (p : Brief Γ d) (q : Brief Γ k) (r : Can Γ m) :
    Can Γ (fun x => PerronTest.solCost (d x) (k x) (m x)) :=
  p.multCost (p.opCost q r)

theorem Brief.leadCost {d k m n : X → ℕ} (p : Brief Γ d) (q : Brief Γ k) (r : Can Γ m) (s : Brief Γ n) :
    Can Γ (fun x => PerronTest.leadCost (d x) (k x) (m x) (n x)) :=
  (p.add (.lit 2)).detCost s (p.solCost q r)

theorem Brief.tableCost {d k m : X → ℕ} (p : Brief Γ d) (q : Brief Γ k) (r : Can Γ m) :
    Can Γ (fun x => PerronTest.tableCost (d x) (k x) (m x)) :=
  (p.add (.lit 2)).detCost q (r.add r)

end WilliamsSSE.Paper.Fast
end
