import Paper.TimeBounds

/-! # Polynomial time for eventual entrywise nonnegativity -/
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

theorem Entries.orbitPossible (p : Entries Γ fun x => ints (A x)) (s : Values Γ u) (q : Brief Γ n) :
    Test Γ fun x => IntegerAlgorithm.orbitPossible (A x) (u x) = true := by
  exact (p.orbitTest s q (p.bitBound q q) (s.bitBound q)).congr fun x => by
    rw [IntegerAlgorithm.orbitPossible,IntegerAlgorithm.orbit_eq]

theorem Entries.orbit (p : Entries Γ fun x => ints (A x)) (s : Values Γ u) (q : Brief Γ n) :
    Test Γ fun x => ∃ i : ℕ, 0 ≤ ints (A x) ^ i *ᵥ u x :=
  (p.orbitPossible s q).congr fun _ => IntegerAlgorithm.orbitPossible_iff ..

end WilliamsSSE.Paper.Fast
end
