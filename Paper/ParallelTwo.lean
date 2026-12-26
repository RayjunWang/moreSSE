import Paper.ParallelPerron

/-! # At least two orbits, with a threshold available in the detector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Signed Periods Streams Growth Finset
variable {m p d j n : ℕ} {A B : Mat m m} {C : Mat n n}

theorem square_trace [Nonempty (Fin m)] (a : Double A p) (hp : 0 < p)
    (hd : 32*p*p ≤ d) : d*d < trace (A^d) := by
  let r := d / (2*p)
  have hr : 16*p ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).mpr (by nlinarith)
  have ed : d < 2^r := (Nat.lt_mul_div_succ d (by omega : 0 < 2*p)).trans_le
    (by rw [mul_comm]; exact exp_bound p r hp hr)
  have e : 0+(r+r)*p ≤ d := by
    have := Nat.div_mul_le_self d (2*p)
    change r * (2*p) ≤ d at this
    nlinarith
  have f : 1 ≤ trace (A^0) := by
    rw [pow_zero,trace_one]
    simpa using (show 1 ≤ Fintype.card (Fin m) from Fintype.card_pos)
  refine lt_of_lt_of_le ?_ (geometric a hp 0 (r+r) (by omega) e)
  rw [pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ed ed) (Nat.le_mul_of_pos_right _ f)

theorem divisor_bound (hd : 0 < d) : d.properDivisors.card + 1 ≤ d := by
  have v : insert 0 d.properDivisors ⊆ range d := by
    intro i h
    rcases mem_insert.mp h with rfl | h
    · exact mem_range.mpr hd
    exact mem_range.mpr (Nat.mem_properDivisors.mp h).2
  have e := card_le_card v
  rwa [card_insert_of_notMem (fun z => (Nat.pos_of_mem_properDivisors z).false),
    card_range] at e

theorem multiple [Nonempty (Fin m)] (a : Double A p) (hp : 0 < p)
    (d : ℕ) [NeZero d] (hd : 32*p*p ≤ d) : d < count d A := by
  have g := square_trace a hp hd
  have e : d * (∑ i ∈ d.properDivisors, (exacts A i).card) ≤
      d.properDivisors.card * trace (A^d) := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j hj =>
      (Nat.mul_le_mul_left _ (small_count _ _ (Nat.pos_of_mem_properDivisors hj))).trans
        (dominates a hp hd (Growth.short (NeZero.pos _) hj)).le
  have v := Nat.mul_le_mul_right (trace (A^d)) (divisor_bound (NeZero.pos d))
  have z := trace_eq_sum A d
  rw [← Nat.insert_self_properDivisors (NeZero.ne d),sum_insert Nat.self_notMem_properDivisors,
    exact_count] at z
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  nlinarith [congrArg (d * ·) z]

end WilliamsSSE.Paper.Parallel
end
