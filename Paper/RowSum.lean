import Paper.RowCore

/-! # Summing a possibly nonlinear function of the nonzero entries -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

theorem tally_eq (b : fits n r = true) (u : unique r = true) (f : ℕ → ℤ → ℤ)
    (zero : ∀ i, f i 0=0) :
    tally r f = ∑ i : Fin n, f i.val (coeff r i.val) := by
  induction r with
  | nil => simp [tally,coeff,zero]
  | cons p r ih =>
    rcases p with ⟨i,x⟩
    obtain ⟨lt,h⟩ := fits_cons.mp b
    simp only [unique,Bool.and_eq_true] at u
    have z := outside u.1
    let a : Fin n := ⟨i,lt⟩
    have eq (j : Fin n) : f j.val (coeff ((i,x)::r) j.val) =
        (if a=j then f i x else 0) + f j.val (coeff r j.val) := by
      by_cases e : a=j
      · subst j
        simp [a,coeff,z,zero]
      have ne : i ≠ j.val := fun q => e (Fin.ext q)
      simp [e,coeff,ne]
    simp only [tally,eq,sum_add_distrib,ih h u.2]
    rw [Fintype.sum_ite_eq]

theorem act_matrix (u : within n R = true) (i : Fin m) (f : ℕ → ℤ) :
    act (atRow R i) f = ∑ j : Fin n, matrix m n R i j * f j.val :=
  act_eq (valid u i) _

theorem tally_matrix (u : within n R = true) (v : proper R = true)
    (i : Fin m) (f : ℕ → ℤ → ℤ) (h : ∀ t, f t 0=0) :
    tally (atRow R i) f = ∑ j : Fin n, f j.val (matrix m n R i j) :=
  tally_eq (valid u i) (simple v i) _ h

end WilliamsSSE.Paper.RowTest
end
