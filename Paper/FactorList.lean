import Paper.ProductsChecked
import Paper.BitExperiment

/-!
# The identification witness as a list of the original rectangular factors
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Binding Codec Protocol Game
open WilliamsSSE (Square ValidWord rectangle decode)
open WilliamsSSE.Checks (flatten rectangle_flatten)
open scoped Classical
variable {d h b : ℕ} {A B : Mat d} {z : Factors d h}

def vertex (A : Mat d) : Square := ⟨d,Matrix.of A⟩

def letter (q : Bool → Mat d) : ℕ × List ℕ × List ℕ :=
  (d,flatten (Matrix.of (q false)),flatten (Matrix.of (q true)))

def factorList (z : Factors d h) : WilliamsSSE.Word :=
  List.ofFn fun i => letter (z i)

theorem factor_length (z : Factors d h) : (factorList z).length = h+1 :=
  List.length_ofFn

theorem factor_at (z : Factors d h) (i : Fin (h+1)) :
    (factorList z)[i.val]'(by rw [factor_length]; exact i.isLt) = letter (z i) := by
  simp only [factorList,List.getElem_ofFn]

theorem vertex_inj {A B : Mat d} : vertex A = vertex B ↔ A = B := by
  constructor
  · intro e
    simp only [vertex,Sigma.mk.injEq,heq_eq_eq,true_and] at e
    exact congrArg Matrix.of.symm e
  · exact congrArg vertex

def joint (q : Bool → Mat d) (s : Bool) : Mat d :=
  Matrix.of (q s) * Matrix.of (q (!s))

theorem joint_eq (z : Factors d h) (i : Fin (h+1)) (s : Bool) :
    joint (z i) s = prodEntry z i s := rfl

theorem first_letter (A B : Mat d) (q : Bool → Mat d) (w : WilliamsSSE.Word) :
    ValidWord (vertex A) (vertex B) (letter q :: w) ↔
      joint q false = A ∧ ValidWord (vertex (joint q true)) (vertex B) w := by
  change (Matrix.of A =
    rectangle d d (flatten (Matrix.of (q false))) *
    rectangle d d (flatten (Matrix.of (q true))) ∧
    ValidWord ⟨d,rectangle d d (flatten (Matrix.of (q true))) *
      rectangle d d (flatten (Matrix.of (q false)))⟩ (vertex B) w) ↔ _
  rw [rectangle_flatten,rectangle_flatten,eq_comm]
  rfl

end SSEID.Circuit.Encoding
end
