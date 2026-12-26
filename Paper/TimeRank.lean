import Paper.TimeBorderTable

/-! # Computing the moment rank and testing a ratio -/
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

theorem Samples.rank (p : Samples Γ u) (a : Brief Γ d) (b : Can Γ D) (c : Can Γ h)
    (r : Brief Γ N) (f : Brief Γ e) (g : Can Γ m) :
    Brief Γ (fun x => rankTest (d x) (D x) (h x) (N x) (e x) (m x) (u x)) := by
  unfold rankTest
  apply (r.add (.lit 1)).maximum
  intro Y Δ v k j t
  have w : Brief Δ k := ⟨j,(r.short.pull v).mono fun y => Nat.le_of_lt_succ (t y)⟩
  exact (((p.pull v).table w (.lit 0)).det w).nonzero (c.pull v) (b.pull v)
    ((f.pull v).mul w) ((a.pull v).tableCost w (g.pull v))

theorem Samples.ratio (p : Samples Γ u) (s : Signed Γ z)
    (a : Brief Γ d) (b : Can Γ D) (c : Can Γ h)
    (f : Brief Γ e) (g : Can Γ m) (t : Brief Γ k) :
    Test Γ (fun x => ratioTest (d x) (D x) (h x) (e x) (m x) (k x) (z x) (u x) = true) := by
  have w := f.mul (t.add (.lit 1))
  exact ((p.border p t).mul (p.border s.constant t)).isPositive c b (w.add w)
    (a.multCost (a.tableCost (t.add (.lit 1)) g))

end WilliamsSSE.Paper.Fast
end
