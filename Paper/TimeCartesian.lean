import Paper.TimeOrbitSize
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-! # The row-major order of a rectangular search -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
open scoped Classical
variable {S : ∀ x, Fin (n x) → Prop}

theorem row_order (m n : ℕ) :
    (List.finRange m).product (List.finRange n) =
      List.ofFn (finProdFinEquiv.symm : Fin (m*n) → Fin m × Fin n) := by
  rw [List.ofFn_mul]
  have e (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      finProdFinEquiv.symm (⟨i.val*n+j.val,h⟩ : Fin (m*n))=(i,j) := by
    apply finProdFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext ((Nat.add_comm ..).trans (congrArg (j.val+·) (Nat.mul_comm ..)))
  simp only [e,List.ofFn_eq_map]
  rw [← List.flatMap_def]
  rfl

theorem Filtered.pick (p : Filtered Γ S) (r : Brief Γ n)
    (e : ∀ x, ∃ i, S x i) (u : ∀ x i j, S x i → S x j → i=j) :
    ∃ i : ∀ x, Fin (n x), Index Γ i ∧ ∀ x, S x (i x) := by
  choose i h using e
  refine ⟨i,r.specIndex ?_,h⟩
  intro Y Δ v j t
  refine (p v t).congr fun y => ⟨u _ _ _ (h _),?_⟩
  intro a
  rw [← a]
  exact h _

end WilliamsSSE.Paper.Fast
end
