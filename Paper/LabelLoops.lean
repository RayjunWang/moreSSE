import Paper.LabelTable
import Paper.LabelProduct

/-! # The two recursions on signed coefficient tables -/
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

theorem Through.plusX (p : Through Γ d F) (q : Through Γ d G) (h : Brief Γ d) :
    Through Γ d (fun x => plus X (F x) (G x)) :=
  p.add (q.mul (one.sub (time.mul p h)) h)

theorem repeat_monomial (h : Brief Γ d) (u : Can Γ i) (k : Brief Γ a) :
    Through Γ d (fun x => fold (List.replicate (a x) (i x))) := by
  refine Through.iterate (L:=fun x l => fold (List.replicate l (i x))) h k
    Through.zero ((Tiny.const 2).mul k.short) ?_ ?_
  · intro x j e
    apply (Factorial.Small.folded _).bigger
    rw [List.length_replicate]
    exact Nat.mul_le_mul_left 2 e
  intro V Δ w j _ _ z
  simp only [List.replicate_succ,fold]
  exact (Through.monomial (u.pull w)).plusX z (h.pull w)

theorem Through.geometric_series (p : Through Γ d F) (h : Brief Γ d) (k : Brief Γ a)
    (q : Short Γ b) (r : ∀ x, Factorial.Small (b x) (F x)) :
    Through Γ d (fun x => geometric (F x) (a x)) := by
  refine Through.iterate (L:=fun x l => geometric (F x) l) h k
    Through.zero (k.short.mul (q.add (.const 1))) ?_ ?_
  · intro x j e
    exact ((r x).geometric_size j).bigger (Nat.mul_le_mul_right _ e)
  intro V Δ w j _ _ z
  exact Through.one.add ((p.pull w).mul z (h.pull w))

end WilliamsSSE.Paper.Fast.Materialize
end
