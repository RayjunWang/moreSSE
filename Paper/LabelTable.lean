import Paper.LabelRead

/-! # Storing finite signed polynomial data for iteration -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial Finset
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}

def column (n : ℕ) (P : Z) : Matrix (Fin (n+1)) (Fin 1) ℤ :=
  Matrix.of fun j _ => P.coeff j.val

theorem Through.entries (p : Through Γ d F) :
    Entries Γ fun x => column (d x) (F x) := by
  intro _ _ v j _ h _
  exact p v h.can (fun y => Nat.le_of_lt_succ (j y).isLt)

theorem of_entries (p : Entries Γ fun x => column (d x) (F x)) :
    Through Γ d F := by
  intro V Δ v i h e
  let j (y : V) : Fin (d (v y)+1) := ⟨i y,Nat.lt_succ_of_le (e y)⟩
  exact p v (show Index Δ j from h) (j:=fun _ => 0) (Can.lit 0)

theorem column_small {P : Z} {k : ℕ} (p : Factorial.Small k P) (m : ℕ) :
    Pivot.Small k (column m P) := by
  intro j _
  change (P.coeff j.val).natAbs ≤ _
  have e := p.coeff j.val
  rw [← Int.natCast_natAbs] at e
  exact_mod_cast e

theorem Through.iterate {L : U → ℕ → Z}
    (h : Brief Γ d) (k : Brief Γ a) (p : Through Γ d fun x => L x 0)
    (q : Short Γ b) (r : ∀ x j, j ≤ a x → Factorial.Small (b x) (L x j))
    (t : ∀ {V : Type} {Δ : View V} (v : Query Δ Γ) {j : V → ℕ}, Brief Δ j →
      (∀ y, j y < a (v y)) → Through Δ (fun y => d (v y)) (fun y => L (v y) (j y)) →
      Through Δ (fun y => d (v y)) (fun y => L (v y) (j y+1))) :
    Through Γ d (fun x => L x (a x)) := by
  apply of_entries
  refine Entries.iterate (w:=fun x j => column (d x) (L x j)) k (h.add (.lit 1)) (.lit 1)
    p.entries q (fun x j e => column_small (r x j e) _) ?_
  intro V Δ v j g u w
  exact (t v g u (of_entries w)).entries

end WilliamsSSE.Paper.Fast.Materialize
end
