import Paper.RowKR

/-! # The unrestricted term of the period-three formula by sparse walks -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def mark (i j u : ℕ) : ℤ := if i ≤ j ∧ i < u then 1 else 0

theorem mark_eq (i j u : Fin m) : mark i j u = yes (Leads i j u) := by
  unfold mark
  split
  · next h => exact (yes_of h).symm
  next h => exact (yes_not h).symm

def triangle (m : ℕ) (R S : Rows) :=
  scan m fun i =>
    walk R S i fun k j =>
      if i ≤ j then walk R S j fun l u =>
        if i < u then along R S u i fun t => mark t k l - mark l t k else 0
      else 0

theorem triangle_at (x : within n R = true) (y : within m S = true)
    (i j : Fin m) (k : Fin n) :
    face (matrix m n R) (matrix n m S) i j k *
      (if i.val ≤ j.val then walk R S j fun l u =>
        if i.val < u then along R S u i fun t => mark t k l - mark l t k else 0
       else 0) =
    ∑ u, ∑ l, ∑ t, freeTerm (matrix m n R) (matrix n m S) i j u k l t := by
  by_cases p : i ≤ j
  · rw [if_pos (show i.val ≤ j.val from p),walk_sum x y j,mul_sum]
    apply sum_congr rfl;intro u _
    rw [mul_sum]
    apply sum_congr rfl;intro l _
    by_cases q : i < u
    · rw [if_pos (show i.val < u.val from q),along_sum x _ u i,mul_sum,mul_sum]
      apply sum_congr rfl;intro t _
      rw [mark_eq,mark_eq,freeTerm,yes_of (show Leads i j u from ⟨p,q⟩)]
      ring
    rw [if_neg (show ¬i.val < u.val from q)]
    simp [freeTerm,Leads,yes,q]
  rw [if_neg (show ¬i.val ≤ j.val from p)]
  simp [freeTerm,Leads,yes,p]

theorem triangle_sum (x : within n R = true) (y : within m S = true) :
    triangle m R S = ∑ i, ∑ j, ∑ u, ∑ k,
      firstPart (matrix m n R) (matrix n m S) i j u k := by
  rw [triangle,scan_sum]
  apply sum_congr rfl;intro i _
  rw [walk_sum x y i]
  apply sum_congr rfl;intro j _
  simp only [triangle_at x y,← free_sum]
  exact sum_comm

end WilliamsSSE.Paper.RowTest
end
