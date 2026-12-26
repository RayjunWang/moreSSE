import Paper.PrimitivePower

/-! # A trace cutoff proportional to p log(p + 1) -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Primitive
open Williams Williams.Components Signed Periods Streams Growth Finset Matrix

variable {m p k d : ℕ} {A : Mat m m}

def rounds (p : ℕ) := 2*(Nat.log 2 p+4)
def cutoff (p : ℕ) := rounds p * (2*p)

theorem rounds_pos (p : ℕ) : 0 < rounds p := by unfold rounds; omega

theorem large (p r : ℕ) (e : rounds p ≤ r) :
    (r+1)*(2*p) ≤ 2^r := by
  induction r,e using Nat.le_induction with
  | base =>
    have x : p ≤ 2^(Nat.log 2 p+1) := (Nat.lt_pow_succ_log_self (by decide) p).le
    have y : rounds p + 1 ≤ 2^(Nat.log 2 p+6) := by
      rw [show Nat.log 2 p + 6 = Nat.log 2 p + 5 + 1 by omega,pow_succ]
      have z := Nat.lt_two_pow_self (n := Nat.log 2 p+5)
      unfold rounds
      omega
    have z : 2*p ≤ 2^(Nat.log 2 p+2) := by
      rw [show Nat.log 2 p + 2 = Nat.log 2 p + 1 + 1 by omega,pow_succ']
      omega
    have u := Nat.mul_le_mul y z
    rw [← pow_add,show Nat.log 2 p+6+(Nat.log 2 p+2) = rounds p by unfold rounds;omega] at u
    exact u
  | succ r _ ih =>
    rw [pow_succ]
    nlinarith

theorem threshold (hd : cutoff p ≤ d) : 2*p ≤ d := by
  exact (Nat.le_mul_of_pos_left _ (rounds_pos p)).trans hd

theorem beats (a : Double A p) (hp : 0 < p) [Nonempty (Fin m)]
    {d : ℕ} (e : cutoff p ≤ d) {j : ℕ} (hj : j+j ≤ d) :
    d * trace (A^j) < trace (A^d) := by
  let r := d / (2*p)
  have hr : rounds p ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < 2*p)).mpr e
  have ed : d < 2^r := (Nat.lt_mul_div_succ d (by omega : 0 < 2*p)).trans_le
    (by rw [mul_comm]; exact large p r hr)
  have t : j+r*p ≤ d := by
    have := Nat.div_mul_le_self d (2*p)
    change r * (2*p) ≤ d at this
    nlinarith
  by_cases z : trace (A^j) = 0
  · obtain ⟨i⟩ := (inferInstance : Nonempty (Fin m))
    rw [z,mul_zero,Matrix.trace]
    have h := later a hp (t := d) (by have := threshold e; omega) i i
    exact (show 0 < (A^d) i i by omega).trans_le
      (single_le_sum (f := fun l => (A^d) l l) (fun _ _ => Nat.zero_le _) (mem_univ i))
  · exact (Nat.mul_lt_mul_of_pos_right ed (by omega)).trans_le
      (geometric a hp _ r ((rounds_pos _).trans_le hr) t)
theorem present [Nonempty (Fin m)] (a : Double A p) (hp : 0 < p)
    (d : ℕ) [NeZero d] (hd : cutoff p ≤ d) : 0 < count d A := by
  have b : 1 < d := by have := threshold hd; omega
  have h : ∑ j ∈ d.properDivisors, (exacts A j).card < trace (A^d) := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [mul_sum]
    have v : d.properDivisors.card ≤ d := calc
      _ ≤ (range d).card := card_le_card (fun i hi => mem_range.mpr (Nat.mem_properDivisors.mp hi).2)
      _ = _ := card_range d
    calc
      _ < ∑ _j ∈ d.properDivisors, trace (A^d) := by
        apply sum_lt_sum_of_nonempty (Nat.nonempty_properDivisors.mpr b)
        intro j hj
        exact lt_of_le_of_lt (Nat.mul_le_mul_left d (small_count A j (Nat.pos_of_mem_properDivisors hj)))
          (beats a hp hd (short (NeZero.pos _) hj))
      _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ v
  have z := trace_eq_sum A d
  rw [← Nat.insert_self_properDivisors (NeZero.ne d),sum_insert Nat.self_notMem_properDivisors,
    exact_count] at z
  omega
theorem quadratic_tail (h : PrimitiveGraph A) (e : ¬ (m = 1 ∧ A = 1)) :
    SG.Tail A (cutoff (m*m+m*m)) := by
  let _ := h.1
  have z : 0 < m := by simpa using Fintype.card_pos (α:=Fin m)
  exact fun d _ hd => present (twice h e) (by positivity) d hd.le

end WilliamsSSE.Paper.Primitive
