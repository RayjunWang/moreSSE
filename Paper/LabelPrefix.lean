import Paper.LabelRead

/-! # Processing the slot lists in increasing order -/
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

def groups (u : SG.Vector N) := List.ofFn (fun i => List.replicate (u i).val i.val)

def part (u : SG.Vector N) (l : ℕ) := fold ((groups u).take l).flatten

theorem part_zero (u : SG.Vector N) : part u 0 = 0 := by simp [part,fold]

theorem part_end (u : SG.Vector N) : part u N = fold (Factorial.digits u) := by
  unfold part
  rw [List.take_of_length_le (by simp [groups])]
  rfl

theorem part_small (u : SG.Vector N) (l : ℕ) :
    Factorial.Small (2*(N*N)) (part u l) := by
  have b : (groups u).flatten.length ≤ N*N := Factorial.length u
  rw [← List.take_append_drop l (groups u),List.flatten_append,List.length_append] at b
  apply (Factorial.Small.folded _).bigger
  exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans b)

theorem fold_append (s t : List ℕ) :
    fold (s++t) = plus X (fold s) (fold t) := by
  induction s with
  | nil => simp [fold,plus]
  | cons j s ih =>
    rw [List.cons_append,fold,fold,ih]
    unfold plus
    ring

theorem part_step (u : SG.Vector N) {l : ℕ} (b : l < N) :
    part u (l+1) = plus X (part u l) (fold (List.replicate (u ⟨l,b⟩).val l)) := by
  have e : l < (groups u).length := by simpa [groups] using b
  unfold part
  rw [List.take_succ_eq_append_getElem e,List.flatten_append,fold_append]
  simp [groups]

end WilliamsSSE.Paper.Fast.Materialize
end
