import Paper.ParallelTwo

/-! # Period counts on matrices indexed by arbitrary finite types -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Signed Periods Streams Growth Finset
variable {m p d j n : ℕ} {A B : Mat m m} {C : Mat n n}
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U : Matrix I I ℕ} {V : Matrix J J ℕ} {R : Matrix I J ℕ} {t : Pin I} {q : Pin J}

abbrev num (I : Type) [Fintype I] := (Fintype.equivFin I).symm

abbrev numbered (U : Matrix I I ℕ) : Mat (Fintype.card I) (Fintype.card I) :=
  U.submatrix (num I) (num I)

def points (U : Matrix I I ℕ) (d : ℕ) [NeZero d] := count d (numbered U)

def orbits (U : Matrix I I ℕ) (d : ℕ) [NeZero d] :=
  Fintype.card (Periods.wheel d (numbered U)).Base

omit [DecidableEq I] in
theorem size (U : Matrix I I ℕ) (d : ℕ) [NeZero d] :
    points U d = orbits U d * d := count_orbits _ _

omit [DecidableEq I] [DecidableEq J] in
theorem move_points (w : Action.Word U V R) (d : ℕ) [NeZero d] : points U d = points V d := by
  induction w with
  | @pair I J _ _ P Q =>
    have e := flip d (P.submatrix (num I) (num J)) (Q.submatrix (num J) (num I))
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv] at e
    exact e
  | join _ _ ih jh => exact ih.trans jh

omit [DecidableEq I] in
theorem below (u : ∀ i j, U i j ≤ (t.core) i j) (d : ℕ) [NeZero d] :
    points U d ≤ points t.core d :=
  subgraph d _ _ id Function.injective_id (fun _ _ => u _ _)

theorem many [Nonempty I] (h : Dense U p) (hp : 0 < p)
    (d : ℕ) [NeZero d] (hd : 32*p*p ≤ d) : 2 ≤ orbits U d := by
  let _ := (num I).symm.nonempty
  have e : Double (numbered U) p := by
    intro i j
    rw [numbered,← reindex_pow]
    exact h _ _
  have g : d < points U d := multiple e hp d hd
  rw [size] at g
  by_contra! bad
  have a := Nat.mul_le_mul_right d (show orbits U d ≤ 1 by omega)
  rw [one_mul] at a
  omega

end WilliamsSSE.Paper.Parallel
end
