import Paper.TimeEquations

/-! # Stationary invertibility without localization arithmetic -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
variable {m l t r : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {R : ∀ x, Pivot.Z (m x) (n x)} {V : ∀ x, Pivot.Z (n x) (m x)}

theorem Entries.inverseFor (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Entries Γ fun x => IntegerAlgorithm.inverseFor (A x) (B x) (R x) := by
  refine (p.reverse q w u s (w.bitBound u s)).congr fun x => ?_
  simp only [IntegerAlgorithm.inverseFor,IntegerAlgorithm.pivot_eq,IntegerAlgorithm.zpow_eq,
    IntegralDet.matrix_eq,PosLag.reverse]

theorem Entries.stationary (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => Stationary.Prescribed (A x) (B x) (R x) := by
  refine (p.checkSigned q w (p.inverseFor q w u s) u s (u.lag s (w.bitBound u s))).congr
    fun x => ?_
  rw [← IntegerAlgorithm.stationary_iff,IntegerAlgorithm.stationary,IntegerAlgorithm.checkSigned_eq]

end WilliamsSSE.Paper.Fast
end
