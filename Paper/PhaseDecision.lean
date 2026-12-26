import Paper.PhaseFunction

/-! # Polynomial time for the entire prescribed-residue question -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.PositiveDelay
open Finset
open Fast
variable {X : Type} {Γ : Fast.View X}
  {a b n d L : X → ℕ} {A : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {i j : ∀ x, Fin (n x)}

theorem access_small (p : Entries Γ fun x => ints (A x)) (m : Brief Γ n)
    (s : Index Γ i) (t : Index Γ j) (g : Brief Γ a) (u : Can Γ d) :
    Test Γ fun x => SmallTest (A x) (i x) (j x) (a x) (d x) := by
  let h := g.mul m.order
  unfold SmallTest
  apply h.some_lt
  intro Y Δ v k w r
  have z : Brief Δ k := ⟨w,(h.short.pull v).mono (fun x => (r x).le)⟩
  have e := ((p.pull v).natPower z (m.pull v)).pathPositive (s.pull v) (t.pull v)
  have y := g.can.pull v
  exact e.and ((w.mod y).eq ((u.pull v).mod y))

/-- No access to the common multiple is needed once the residue d is given. -/
theorem decision (p : Entries Γ fun x => ints (A x)) (m : Brief Γ n)
    (s : Index Γ i) (t : Index Γ j) (u : Can Γ d)
    (r : ∀ x, Components.Recurrent (A x)) (h : ∀ x, 0<L x)
    (l : ∀ x, period (A x) (i x) ∣ L x) :
    Test Γ fun x => Route (A x) (i x) (j x) (L x) (d x) := by
  have g := access_gcd (access_period p m s) (access_period p m t)
    (fun x => (period_spec (r x) _).1)
  exact (access_small p m s t g u).congr fun x => (short_test (r x) (h x) (l x) _ _).symm

end WilliamsSSE.Paper.PhaseOrder
end
