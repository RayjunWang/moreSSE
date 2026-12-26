import Paper.TimeLabels

/-! # Quantification and addition over a labelled finite set -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset
variable {I J : X → Type}

theorem Labels.all {S : ∀ x, I x → Prop} (D : Labels Γ I)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Known (D.pull v) i → Test Δ fun y => S (v y) (i y)) :
    Test Γ fun x => ∀ i, S x i := by
  refine (D.length.allFin (S:=fun x k => S x ((D.enum x).symm k)) ?_).congr fun x => ?_
  · intro Y Δ v i c
    exact h v ((D.pull v).atIndex c)
  exact (D.enum x).symm.surjective.forall.symm

theorem Labels.sum [∀ x, Fintype (I x)] {u : ∀ x, I x → ℤ} (D : Labels Γ I)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Known (D.pull v) i → Signed Δ fun y => u (v y) (i y)) :
    Signed Γ fun x => ∑ i, u x i := by
  refine (Signed.sumFin (u:=fun x k => u x ((D.enum x).symm k)) D.length ?_).congr
    (fun x => Equiv.sum_comp (D.enum x).symm (u x))
  intro Y Δ v i c
  exact h v ((D.pull v).atIndex c)

end WilliamsSSE.Paper.Fast
end
