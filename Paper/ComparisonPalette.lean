import Paper.PrimitivePower

/-! # Separating primitive comparisons with a quadratic power -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparisons
open Williams Williams.Components WilliamsSSE.Signed WilliamsSSE.Actions WilliamsSSE.SG WilliamsSSE.Growth

variable {u m n k l : ℕ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def Separates (A : Matrix I I ℕ) (B : Matrix J J ℕ) {α : Type}
    (f : Matrix I J ℕ → α) :=
  ∀ {U W : Matrix I J ℕ} {V Z : Matrix J I ℕ} {k l : ℕ},
    Lag A B U V k → Lag A B W Z l → f U = f W → Realizes A A (U*Z)

def length (u : ℕ) := u*u+u*u+1

theorem length_pos (u : ℕ) : 0<length u := Nat.succ_pos _

theorem enough {A : Mat m m} (h : PrimitiveGraph A) (t : m≤u) :
    (m=1 ∧ A=1) ∨ Double A (length u) := by
  by_cases r : m=1 ∧ A=1
  · exact .inl r
  have a := Nat.mul_le_mul t t
  have b : 0<m := by obtain ⟨⟨i⟩,_⟩ := h;exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  exact .inr (later (Primitive.twice h r) (by positivity) (by unfold length;omega))

def degree (u : ℕ) := cutoffAt (length u)
abbrev Palette (u : ℕ) := SG.Vector (degree u)

section Model
variable {A : Mat m m} {B : Mat n n} {U W : Mat m n} {V Z : Mat n m}

def cost (u : ℕ) (A : Mat m m) (B : Mat n n) (U : Mat m n) : Palette u :=
  Classical.epsilon (WordCost (degree u) A B U)

theorem priced (u : ℕ) (h : Lag A B U V k) :
    WordCost (degree u) A B U (cost u A B U) :=
  Classical.epsilon_spec (exists_cost _ h)

/-- Comparing two forward matrices only uses a bound for the source. -/
theorem primitive_fin (lift : FiniteMixing) (h : PrimitiveGraph A) (b : m ≤ u) (B : Mat n n) :
    Separates A B (cost u A B) := by
  intro U W V Z k l s t e
  have q := compose s (reverse_lag t)
  rcases enough h b with ⟨_,v⟩|d
  · exact trivial_pair q v v
  have z := priced u (reverse_lag t)
  have x := WordCost.add s.left (priced u s) z
  have y := WordCost.add t.left (priced u t) z
  rw [e] at x
  rw [t.first] at y
  have mem := necessary (Actions.word (Action.Word.delay A l)) y
  exact lift h.1 h.1 (length_pos _) d d q
    ⟨_,x,(actual q _).mp mem⟩

end Model

def paint (u : ℕ) (A : Matrix I I ℕ) (B : Matrix J J ℕ) (U : Matrix I J ℕ) : Palette u :=
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  cost u (A.submatrix e e) (B.submatrix f f) (U.submatrix e f)

theorem primitive (lift : FiniteMixing) {A : Matrix I I ℕ} (h : PrimitiveGraph A)
    (b : Fintype.card I ≤ u) (B : Matrix J J ℕ) :
    Separates A B (paint u A B) := by
  intro U W V Z k l s t v
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  have a := primitive_fin lift (Corners.prim_change h e) b (B.submatrix f f)
    (Corners.lag_change s e f) (Corners.lag_change t e f) v
  rw [Matrix.submatrix_mul_equiv] at a
  exact Realizes.undo e e a

end WilliamsSSE.Paper.Comparisons
end
