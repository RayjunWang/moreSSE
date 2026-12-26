import Paper.LabelPrefix
import Paper.LabelLoops
import Paper.TimeColors

/-! # Computing the polynomial of an arbitrary residue vector -/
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

theorem digits_fold (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun x => fold (Factorial.digits (v x))) := by
  refine Through.congr (F:=fun x => part (v x) (n x)) ?_ (fun x => part_end (v x))
  refine Through.iterate (L:=fun x l => part (v x) l) h b
    (Through.zero.congr fun x => (part_zero _).symm)
    ((Tiny.const 2).mul (b.short.mul b.short)) (fun x l _ => part_small _ _) ?_
  intro V Δ w j r e z
  let l (y : V) : Fin (n (w y)) := ⟨j y,e y⟩
  have u : Brief Δ (fun y => (v (w y) (l y)).val) :=
    ⟨t w (i:=l) r.can,(b.pull w).short.mono fun y => (v _ (l y)).isLt.le.trans (e y)⟩
  exact (z.plusX (repeat_monomial (h.pull w) r.can u) (h.pull w)).congr
    fun y => (part_step _ (e y)).symm

theorem label_x (h : Brief Γ d) (b : Brief Γ n) (t : Colors Γ v) :
    Through Γ d (fun y => Factorial.x (v y)) :=
  (digits_fold h b t.neg).cut (b.can.sub (.lit 1))

end WilliamsSSE.Paper.Fast.Materialize
end
