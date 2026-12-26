import Paper.PublicTest

/-!
# Fixing one arbitrary true instance and auxiliary string per parameter
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Privacy
open Rates Binding Codec Protocol Game
open scoped Classical
variable {A B : ℕ → Type} {u s w : ℕ → ℕ}
variable {Q : Ports A} {R : Ports B} {G : ∀ n, Generator (level n)}
variable {V : Verifier u A B}
variable [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Nonempty (B n)]

theorem frozen_cost {F : Observer u w A} (hF : Efficient Q F) (hw : Poly w)
    (hV : Cost Q R V) (x : ∀ n, TrueCase (level n) (u n)) :
    LearningCost (fun n => frozen V F n (x n)) Q R where
  narrow := hV.narrow
  fair := hV.fair
  init := hV.init.comp ((Gets.fixed (fun n => (x n).val.1)).paired (Gets.input R))
  plan := hV.step (Gets.fixed (fun n => (x n).val.1))
  terminal := by
    refine ⟨w, hw, (fun n => F n (x n).val.1), ?_, fun n => evaluates F n (x n).val.1⟩
    unfold Efficient at hF
    exact hF.apply ((Gets.fixed (fun n => (x n).val.1)).paired
      (Gets.input (Circuit.pair (opt Q) (raw w))))

theorem at_inputs (hG : Identification G) (hs : Poly s) {F : Observer u w A}
    (hF : Efficient Q F) (hw : Poly w) (hV : Cost Q R V)
    (x : ∀ n, TrueCase (level n) (u n)) :
    Negligible (fun n => (advantage V G s F n (x n) : ℝ)) := by
  have h := hG.privateLearning s hs _ _ _ (frozen_cost hF hw hV x)
  simp only [advantage_eq]
  exact h.2.2

end SSEID.Circuit.Privacy
end
