import Paper.TimePathTest

/-! # Orbit tests at a given vertex and pair of indices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix Williams.PositiveDelay
variable {m t k l : X → ℕ} {A : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {u : ∀ x, Fin (n x) → ℤ} {i j : ∀ x, Fin (n x)}

theorem Entries.residue (p : Entries Γ fun x => ints (A x)) (s : Values Γ u) (q : Brief Γ n)
    (r : Brief Γ a) (w : Brief Γ b) (j : Index Γ i) (e : Brief Γ k) (f : Brief Γ t) :
    Test Γ fun x => residueTest (A x) (u x) (a x) (b x) (i x) (k x) (t x) = true := by
  have y := p.natPower e q
  have h := y.internal q j
  exact h.phase y (p.shift s f q) ((y.classAt q j).locate q) q (q.order.width r)
    (q.order.inputWidth r w) (q.order.width r)

theorem Entries.orbitTest (p : Entries Γ fun x => ints (A x)) (s : Values Γ u) (q : Brief Γ n)
    (r : Brief Γ a) (w : Brief Γ b) :
    Test Γ fun x => PerronTest.orbitTest (A x) (u x) (a x) (b x) = true := by
  simp only [PerronTest.orbitTest,decide_eq_true_eq]
  apply q.allFin
  intro Y Δ v i j
  apply ((q.order.add (.lit 1)).pull v).allFin
  intro Z Θ g k z
  let d := v.comp g
  have k₀ := z.brief ((q.order.add (.lit 1)).pull d)
  have l := j.pull g
  apply ((Can.lit 0).lt z.can).imp
  apply (((p.pull d).natPower k₀ (q.pull d)).pathPositive l l).imp
  apply k₀.allFin
  intro R Ξ m t y
  let e := d.comp m
  exact (p.pull e).residue (s.pull e) (q.pull e) (r.pull e) (w.pull e) (l.pull m)
    (k₀.pull m) (y.brief (k₀.pull m))

end WilliamsSSE.Paper.Fast
end
