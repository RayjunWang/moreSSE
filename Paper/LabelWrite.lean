import Paper.LabelCompanion
import Paper.TimeEncode
import Paper.BinaryInput

/-! # The full binary output in the manuscript's matrix format -/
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

open Machine.Binary

theorem write_matrix {A : U → Square} (h : Brief Γ fun x => (A x).1)
    (t : ∀ {V : Type} {Δ : View V} (w : Query Δ Γ)
      {i j : ∀ y, Fin (A (w y)).1}, Index Δ i → Index Δ j →
        Can Δ (fun y => (A (w y)).2 (i y) (j y))) :
    Can Γ fun x => write (A x) 1 := by
  apply h.can.push
  refine (h.mul h).encode (u:=fun x => stream (A x)) (.lit 1) ?_
  intro V Δ w k u
  have z := h.can.pull w
  exact t w (i:=fun y => (k y).divNat) (j:=fun y => (k y).modNat)
    (u.can.div z) (u.can.mod z)

theorem construct (b : Brief Γ n) (t : Colors Γ v) :
    Can Γ fun x => write (representative (v x)) 1 := by
  refine write_matrix (A:=fun x => representative (v x)) ((levels b).mul (.lit 3)) ?_
  intro V Δ w i j h k
  exact representative_read (b.pull w) (t.pull w) h k

end WilliamsSSE.Paper.Fast.Materialize
end
