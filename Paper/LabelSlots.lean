import Paper.LabelReturns

/-! # Locating the two slots of a return block -/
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

theorem select3 {j : U → Fin 3} {u : U → Fin 3 → ℕ} (r : Index Γ j)
    (h : ∀ l, Can Γ fun x => u x l) : Can Γ fun x => u x (j x) := by
  refine ((r.can.eq (.lit 0)).ite (h 0) ((r.can.eq (.lit 1)).ite (h 1) (h 2))).congr
    fun x => ?_
  have t (l : Fin 3) :
      (if l.val = 0 then u x 0 else if l.val = 1 then u x 1 else u x 2) = u x l := by
    fin_cases l <;> rfl
  exact t _

theorem slots {j l : U → Fin 3} (b : Brief Γ n) (t : Colors Γ v) (h : Brief Γ i)
    (p : Index Γ j) (q : Index Γ l) :
    Can Γ fun x => returns (v x) (i x) (slotNumbers.symm (j x)) (slotNumbers.symm (l x)) := by
  refine select3 (u:=fun x s =>
    returns (v x) (i x) (slotNumbers.symm s) (slotNumbers.symm (l x))) p ?_
  intro s
  exact select3 (u:=fun x r =>
    returns (v x) (i x) (slotNumbers.symm s) (slotNumbers.symm r)) q
      (fun r => entry b t h _ _)

theorem slot_id {j l : U → Fin 3} (p : Index Γ j) (q : Index Γ l) :
    Can Γ fun x => (1 : Matrix Slot Slot ℕ) (slotNumbers.symm (j x))
      (slotNumbers.symm (l x)) := by
  refine ((p.eq q).ite (.lit 1) (.lit 0)).congr fun x => ?_
  simp only [Matrix.one_apply,slotNumbers.symm.injective.eq_iff]

end WilliamsSSE.Paper.Fast.Materialize
end
