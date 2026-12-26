import Paper.TimeProblemRemove

/-! # Polynomial bit time for the prescribed-action problem on arbitrary integral rectangles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m : X → ℕ} {A : ∀ x, Mat (m x) (m x)} {B : ∀ x, Mat (n x) (n x)}
  {R : ∀ x, Pivot.Z (m x) (n x)}

theorem Entries.verify (p : Entries Γ fun x => ints (A x))
    (q : Entries Γ fun x => ints (B x)) (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => Prescription.verify (Prescription.relabel Stair.test) (A x) (B x) (R x)
      = true := by
  let C := fun x => Reduction.instanceOf (A x) (B x) (trimmed (B x) (R x))
  have z : Reduction.Ready Γ C := Reduction.Input.fin p q (w.trim q s) u s
  have d (x) : (C x).dim ≤ m x+n x := by
    change Fintype.card (Fin (m x))+Fintype.card (Fin (n x)) ≤ _
    simp
  apply ((p.lagPossible q w u s).and (z.remove (u.add s) d)).congr
  intro x
  have e : IntegralDet.matrix (R x * IntegerAlgorithm.zpow (ints (B x)) (n x)) =
      trimmed (B x) (R x) := by
    rw [IntegralDet.matrix_eq,IntegerAlgorithm.zpow_eq,trimmed,Fintype.card_fin]
  rw [Prescription.verify,Bool.and_eq_true,e]
  rfl

theorem Entries.requested (p : Entries Γ fun x => ints (A x))
    (q : Entries Γ fun x => ints (B x)) (w : Entries Γ R) (u : Brief Γ m) (s : Brief Γ n) :
    Test Γ fun x => Requested (A x) (B x) (R x) :=
  (p.verify q w u s).congr fun _ =>
    Prescription.verify_iff (Prescription.correct_relabel Stair.good)

def requested (z : Triple) := Requested z.1.2 z.2.1.2 z.2.2

theorem requested_time : Polytime tripleSize tripleCode (fun x => bit (requested x)) := by
  obtain ⟨p,q,w,u,s⟩ := triple_read
  exact (p.requested q w u s).compute.rebase triple_cost

end WilliamsSSE.Paper.Fast
end
