import Paper.DilationIndex

/-! # Exact counts and divisibility of the orbit multiplicities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

open Finset

theorem power (c m : ℕ) [NeZero m] (t : ℕ) (i j : Fin m) :
    (graph c m ^ t) i j = if i+t=j then c^t else 0 := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,sum_eq_single_of_mem (i+n) (mem_univ _)]
    · rw [ih, if_pos rfl]
      simp only [graph,Matrix.of_apply,Nat.cast_succ,← add_assoc,pow_succ]
      split <;> simp
    intro l _ h
    rw [ih,if_neg (Ne.symm h),zero_mul]

theorem trace (c m : ℕ) [NeZero m] (t : ℕ) :
    Matrix.trace (graph c m ^ t) = if m ∣ t then m*c^t else 0 := by
  by_cases v : m ∣ t <;> simp [Matrix.trace,power,Fin.natCast_eq_zero,v]

theorem empty (c : ℕ) (h : ¬m ∣ d) : IsEmpty (Reps c m d) :=
  ⟨fun x => h (multiple x.val.val)⟩

theorem first_count (c m : ℕ) [NeZero m] : Fintype.card (Reps c m m) = c^m := by
  have e := Streams.trace_eq_sum (graph c m) m
  rw [trace,if_pos dvd_rfl,sum_eq_single_of_mem m (Nat.mem_divisors_self _ (NeZero.ne m)),
    Streams.exact_count,count_orbits,mul_comm] at e
  · exact Nat.eq_of_mul_eq_mul_right (NeZero.pos _) e.symm
  intro d v z
  let : NeZero d := ⟨(Nat.pos_of_mem_divisors v).ne'⟩
  have h : ¬m ∣ d := fun t => z (Nat.dvd_antisymm (Nat.dvd_of_mem_divisors v) t)
  let _ := empty c h
  rw [Streams.exact_count,count_orbits]
  exact (congrArg (· * d) (Fintype.card_eq_zero (α:=Reps c m d))).trans (zero_mul _)

omit [NeZero d] in
theorem count_divides (c m : ℕ) [NeZero m] (d : ℕ) (hd : 0 < d) :
    m*c^m ∣ (Streams.exacts (graph c m) d).card := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let : NeZero d := ⟨hd.ne'⟩
    have a : m*c^m ∣ Matrix.trace (graph c m ^ d) := by
      rw [trace]
      split
      · rename_i e
        exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_of_dvd hd e))
      exact dvd_zero _
    have z := Nat.mem_divisors_self d hd.ne'
    rw [Streams.trace_eq_sum,← add_sum_erase _ _ z] at a
    have b : m*c^m ∣ ∑ i ∈ d.divisors.erase d, (Streams.exacts (graph c m) i).card := by
      apply dvd_sum
      intro i hi
      obtain ⟨ne,u⟩ := mem_erase.mp hi
      exact ih i ((Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors u)).lt_of_ne ne)
        (Nat.pos_of_mem_divisors u)
    exact (Nat.dvd_add_left b).mp a

end WilliamsSSE.Paper.Dilation
end
