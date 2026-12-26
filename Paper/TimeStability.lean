import Paper.TimeOperator

/-! # The Lyapunov decision and all its principal minors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix
variable {d D h e m k l : X → ℕ} {z : X → ℤ} {V : ∀ x, PerronTest.Square (k x) ℤ}

theorem Entries.stable (p : Entries Γ V) (q : Signed Γ z) (t : Brief Γ k)
    (a : Brief Γ d) (b : Can Γ D) (c : Can Γ h) (f : Brief Γ e) (g : Can Γ m) :
    Test Γ (fun x => stability (d x) (D x) (h x) (e x) (m x) (z x) (V x) = true) := by
  have s := (p.operator q t).det.nonzero c b (f.opDegree t) (a.opCost t g)
  let P (x : X) (i : Fin (k x+1)) :=
    PerronTest.isPositive (h x) (D x) (solDegree (e x) (k x)*i.val)
      (leadCost (d x) (k x) (m x) i.val)
      (PerronTest.leading (PerronTest.solution (z x) (V x)) i.val (Nat.le_of_lt_succ i.isLt)) = true
  refine (s.and ((t.add (.lit 1)).allFin (S:=P) ?_)).congr (fun x => ?_)
  · intro Y Δ v i w
    have j := w.brief ((t.add (.lit 1)).pull v)
    have y := ((p.solution q t).pull v).lead j (fun y => Nat.le_of_lt_succ (i y).isLt)
    exact y.isPositive (c.pull v) (b.pull v) (((f.solDegree t).pull v).mul j)
      ((a.pull v).leadCost (t.pull v) (g.pull v) j)
  simp only [stability,Bool.and_eq_true,decide_eq_true_eq,P]

end WilliamsSSE.Paper.Fast
end
