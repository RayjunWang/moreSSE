import Paper.TimeRank

/-! # Integer decision on the moment sequence -/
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
variable {u w : X → ℕ → ℤ} {N : X → ℕ}

theorem Samples.judge (p : Samples Γ u) (s : Signed Γ z)
    (a : Brief Γ d) (b : Can Γ D) (c : Can Γ h)
    (r : Brief Γ N) (f : Brief Γ e) (g : Can Γ m) :
    Test Γ (fun x => PerronTest.judge (d x) (D x) (h x) (N x)
      (e x) (m x) (z x) (u x) = true) := by
  have t := p.rank a b c r f g
  have L := (p.advance t).stable ((p.table t (.lit 0)).det t) t a b c (f.mul t)
    (a.tableCost t g)
  exact (L.not.or (p.ratio s a b c f g t)).congr fun _ => decide_eq_true_iff.symm

end WilliamsSSE.Paper.Fast
end
