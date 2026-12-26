import Paper.LabelScalar
import Paper.LabelTriple

/-! # Nonnegative coefficients of the companion return blocks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}

theorem entry (b : Brief Γ n) (t : Colors Γ v) (h : Brief Γ i) (s r : Slot) :
    Can Γ (fun x => returns (v x) (i x) s r) := by
  have q := h.add (.lit 1)
  have p := (triple q b t s r).coeff q.can fun _ => le_rfl
  refine (p.sub (scalar_coeff b h)).neg.congr fun x => ?_
  simp only [returns,Matrix.of_apply,diagram,Matrix.sub_apply,Factorial.flat,coeff_sub]

end WilliamsSSE.Paper.Fast.Materialize
end
