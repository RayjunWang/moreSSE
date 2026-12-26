import Paper.LocalityRead

/-!
# Numbering incoming arrows through a partition of rows
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}

/-- Each named edge with a specified target has a unique source row and local number. -/
structure Rows (g : Fin m → Fin n) (live : Fin m → Prop) (R : Mat m l) (B : Mat n l)
    (name : Fin m → Fin l → ℕ → ℕ) : Prop where
  land : ∀ i j a, live i → a < R i j → name i j a < B (g i) j
  once : ∀ i k j a b, live i → live k → a < R i j → b < R k j →
    g i = g k → name i j a = name k j b → i = k ∧ a = b
  reach : ∀ x j a, a < B x j →
    ∃ i b, live i ∧ g i = x ∧ b < R i j ∧ name i j b = a

def gate (g : Fin m → Fin n) (live : Fin m → Prop) : Mat n m := by
  classical
  exact Matrix.of fun j i => if live i ∧ g i = j then 1 else 0

theorem gate_eq {live : Fin m → Prop} {j : Fin n} {i : Fin m} {a : ℕ} :
    a < gate g live j i ↔ live i ∧ g i = j ∧ a = 0 := by
  classical
  simp only [gate,Matrix.of_apply]
  split <;> simp_all

def Always (_i : Fin m) : Prop := True

end WilliamsSSE.Paper.ShortEdges
end
