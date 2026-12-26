import Paper.LongVertexRow

/-! # Every nontrivial motion increases the level of a vertex -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


def height : V t → ℕ
  | .inl u => if u = 0 then 0 else if u = 1 then 1 else t+2
  | .inr v => v.val+1

theorem height_bound (i : V t) : height i ≤ t+2 := by
  cases i <;> simp [height] <;> (try split_ifs) <;> omega

theorem climbs (i j : V t) (p : G t a h i j ≠ 0) :
    height i < height j ∨ (i = j ∧ ∃ k, i = .inl k) := by
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;> simp [G,core,height] at p ⊢
  · have w : i = 0 := by
      by_contra b
      simp [G,b] at p
    rw [w]; exact .inl (Nat.succ_pos _)
  · have w : j = 2 := by
      by_contra b
      simp [G,b] at p
    rw [w]
    exact .inl (by change i.val+1 < t+2; omega)
  · have w : i < j := by
      by_contra b
      simp [G,b] at p
    exact .inl (Nat.succ_lt_succ w)

theorem power_climbs (i j : V t) (p : (G t a h ^ (k+1)) i j ≠ 0) :
    height i < height j ∨ (i = j ∧ ∃ u, i = .inl u) := by
  induction k generalizing i with
  | zero =>
    rw [pow_one] at p
    exact climbs i j p
  | succ k ih =>
    rw [pow_succ',Matrix.mul_apply] at p
    obtain ⟨b,_,q⟩ := exists_ne_zero_of_sum_ne_zero p
    obtain ⟨e,d⟩ := mul_ne_zero_iff.mp q
    rcases climbs i b e with w|⟨rfl,_⟩
    · rcases ih b d with v|⟨rfl,_⟩
      · exact .inl (w.trans v)
      exact .inl w
    exact ih i d

theorem loops (i : V t) : (∃ n : ℕ, 0 < n ∧ (G t a h ^ n) i i ≠ 0) ↔
    ∃ j, i = .inl j := by
  constructor
  · rintro ⟨_|n,e,p⟩
    · omega
    exact ((power_climbs i i p).resolve_left (lt_irrefl _)).2
  rintro ⟨j,rfl⟩
  refine ⟨1,one_pos,?_⟩
  rw [pow_one]
  fin_cases j <;> exact one_ne_zero

end WilliamsSSE.Paper.Words.Long
end
