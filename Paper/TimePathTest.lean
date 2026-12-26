import Paper.TimeLocate

/-! # Finding the class of a vertex from the entries of a matrix -/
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

theorem Entries.pathPositive (p : Entries Γ fun x => ints (A x)) (s : Index Γ i)
    (r : Index Γ j) : Test Γ fun x => A x (i x) (j x) ≠ 0 :=
  ((p.get s r).eq (.lit 0)).not.congr fun x => by simp [ints]

theorem Entries.path (p : Entries Γ fun x => ints (A x)) (q : Brief Γ n)
    (s : Index Γ i) (r : Index Γ j) :
    Test Γ fun x => Orbit.Path (A x) (i x) (j x) := by
  unfold Orbit.Path
  apply q.order.existsFin
  intro Y Δ v k c
  have z := c.brief (q.order.pull v)
  exact ((p.pull v).natPower z (q.pull v)).pathPositive (s.pull v) (r.pull v)

theorem Entries.classAt (p : Entries Γ fun x => ints (A x)) (q : Brief Γ n) (s : Index Γ i) :
    Filtered Γ (fun x j => Orbit.Path (A x) (i x) j ∧ Orbit.Path (A x) j (i x)) := by
  intro Y Δ v j t
  exact ((p.pull v).path (q.pull v) (s.pull v) t).and
    ((p.pull v).path (q.pull v) t (s.pull v))

theorem Entries.internal (p : Entries Γ fun x => ints (A x)) (q : Brief Γ n) (s : Index Γ i) :
    Table ((p.classAt q s).labels q) fun x => ints (Orbit.inside (A x) (i x)) := by
  have w := (p.classAt q s).locate q
  intro Y Δ v j k r t
  exact p v (w v r) (w v t)

end WilliamsSSE.Paper.Fast
end
