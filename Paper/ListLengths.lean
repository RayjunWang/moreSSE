import Paper.Products

/-! # Numbering finite matrices without changing the number of steps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}

noncomputable section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {X : Matrix I I ℕ} {Y : Matrix J J ℕ} {Z : Matrix K K ℕ}

def numbers (I : Type) [Fintype I] := (Fintype.equivFin I).symm

def listed (X : Matrix I I ℕ) := X.submatrix (numbers I) (numbers I)

def steps (X : Matrix I I ℕ) (Y : Matrix J J ℕ) (k : ℕ) :=
  Length (listed X) (listed Y) k

theorem steps.valid (h : steps X Y k) :
    ∃ z, ValidWord ⟨_,listed X⟩ ⟨_,listed Y⟩ z ∧ z.length = k :=
  length_iff.mp h

theorem steps.empty (X : Matrix I I ℕ) : steps X X 0 :=
  ⟨_,_,.nil _⟩

theorem steps.single {R : Matrix I J ℕ} {S : Matrix J I ℕ}
    (h : R*S=X) (t : S*R=Y) : steps X Y 1 :=
  Length.step (P:=R.submatrix (numbers I) (numbers J)) (Q:=S.submatrix (numbers J) (numbers I))
    (by rw [Matrix.submatrix_mul_equiv,h]; rfl)
    (by rw [Matrix.submatrix_mul_equiv,t]; rfl)

theorem steps.concat (p : steps X Y k) (q : steps Y Z l) : steps X Z (k+l) :=
  Length.join p q

theorem steps.lag [DecidableEq I] [DecidableEq J] (p : steps X Y k) :
    ∃ R S, Lag X Y R S k := by
  obtain ⟨U,V,w⟩ := Length.lag p
  have h := Corners.lag_change w (numbers I).symm (numbers J).symm
  have eqX : (listed X).submatrix (numbers I).symm (numbers I).symm = X := by
    ext i j
    simp [listed]
  have eqY : (listed Y).submatrix (numbers J).symm (numbers J).symm = Y := by
    ext i j
    simp [listed]
  rw [eqX,eqY] at h
  exact ⟨_,_,h⟩

theorem steps.lower [DecidableEq I] [DecidableEq J]
    (low : ∀ {R S d}, Lag X Y R S d → k ≤ d)
    {w : WilliamsSSE.Word} (h : ValidWord ⟨_,listed X⟩ ⟨_,listed Y⟩ w) : k ≤ w.length := by
  obtain ⟨_,_,p⟩ := steps.lag (X:=X) (Y:=Y) (k:=w.length) (of_valid h)
  exact low p

end

end WilliamsSSE.Paper.Words
