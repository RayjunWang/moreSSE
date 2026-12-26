import Paper.LabelSlots

/-! # Reading the numbered companion in the given basis -/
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

variable {j l : ∀ x, Fin (span (n x)+1)} {s r : U → Fin 3}

theorem compact_read (b : Brief Γ n) (t : Colors Γ v) (h : Index Γ j) (k : Index Γ l)
    (p : Index Γ s) (q : Index Γ r) :
    Can Γ fun x => system (v x) (j x,slotNumbers.symm (s x)) (l x,slotNumbers.symm (r x)) := by
  have a := slots b t (h.brief (levels b)) p q
  have e : Index Γ (fun x => (0 : Fin (span (n x)+1))) := Can.lit 0
  refine ((k.eq e).ite a
    ((k.can.eq (h.can.add (.lit 1))).ite (slot_id p q) (.lit 0))).congr fun x => ?_
  simp only [system,compact,Matrix.of_apply,block]
  split_ifs <;> rfl

theorem representative_read (b : Brief Γ n) (t : Colors Γ v)
    {i j : ∀ x, Fin (representative (v x)).1} (h : Index Γ i) (k : Index Γ j) :
    Can Γ fun x => (representative (v x)).2 (i x) (j x) :=
  compact_read (j:=fun x => (i x).divNat) (l:=fun x => (j x).divNat)
    (s:=fun x => (i x).modNat) (r:=fun x => (j x).modNat) b t
    (h.can.div (.lit 3)) (k.can.div (.lit 3)) (h.can.mod (.lit 3)) (k.can.mod (.lit 3))

end WilliamsSSE.Paper.Fast.Materialize
end
