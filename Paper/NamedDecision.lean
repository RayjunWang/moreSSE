import Paper.NamedReading

/-! # The two named-periodic-point decision theorems -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}
open scoped Fin.CommRing Fin.NatCast
variable {l : ℕ} [NeZero l] {x : Point d A} {y : Point l A} {f : Moves A B}

def Realizes (e : D B ≃ₗ[ℤ] D A) (xs : List (Request m n)) :=
  ∃ (k : ℕ) (P : Mat m n) (f : Moves A B), Delayed A B k P f ∧
    Models e.toLinearMap P k ∧ Answers f xs

theorem realizes_iff : Realizes e xs ↔ By e xs := by
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun h => and_congr_right fun _ => answers_iff h

theorem decide_variable (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (g : ¬ (m=1 ∧ A=1)) :
    variableAction A B xs=true ↔
      ∃ (k : ℕ) (P : Mat m n) (f : Moves A B), Delayed A B k P f ∧ Answers f xs := by
  rw [any_word a b g]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun h => (answers_iff h).symm

theorem decide_fixed (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (g : ¬ (m=1 ∧ A=1)) (x : Rep A B) (o : Ordered e) (s : Models e.toLinearMap x.U x.a) :
    fixedAction x xs=true ↔ Realizes e xs := by
  rw [fixed_iff a b g x o s,realizes_iff]

theorem decide_given (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (g : ¬ (m=1 ∧ A=1)) :
    specified A B U V k c xs=true ↔ Lag A B U V k ∧
      ∃ e : D B ≃ₗ[ℤ] D A, Ordered e ∧ Models e.toLinearMap U c ∧ Realizes e xs := by
  simp only [specified_iff a b g,realizes_iff]

end WilliamsSSE.Paper.Named
end
