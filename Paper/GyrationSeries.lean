import SSE

/-!
# The half turns contributed by one sign, including the exact cutoff
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SignGyration
open Finset WilliamsSSE.Orbits WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
variable {N d m n : ℕ}

variable [NeZero d]

def term (N d : ℕ) [NeZero d] := SG.rotation N d (Orbits.half d)

theorem read (j : Fin N) :
    term N d j = if d=j.val+1 then Orbits.half (j.val+1) else 0 := by
  by_cases e : d=j.val+1
  · subst d
    simp [term,SG.rotation,SG.transfer]
  · simp [term,SG.rotation,e]

theorem term_eq {b : ℕ} [NeZero b] (e : d = b) : term N d = term N b := by
  subst b
  rfl

theorem sum_until (N d u : ℕ) [NeZero d] :
    SG.sign N d = (∑ k ∈ range u, term N (2^(k+1)*d)) + SG.sign N (2^u*d) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ,add_assoc]
    apply ih.trans
    apply congrArg (_ + ·)
    convert SG.link N (2^u*d) using 1
    have e : 2^(u+1)*d = 2^u*d + 2^u*d := by ring
    rw [term_eq e,e]
    rfl

theorem late (j : Fin N) {k : ℕ} (u : N ≤ k) : ¬ 2^(k+1) ∣ j.val+1 := by
  intro v
  have l := Nat.le_of_dvd (by omega : 0 < j.val+1) v
  have e := Nat.lt_two_pow_self (n:=k+1)
  omega

theorem sign_entry (j : Fin N) :
    SG.sign N d j =
      ∑ k ∈ range N, if 2^(k+1)*d = j.val+1 then Orbits.half (j.val+1) else 0 := by
  have p : N < 2^N*d := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_mul_of_pos_right _ (NeZero.pos d))
  rw [sum_until N d N,SG.beyond _ _ p,add_zero,Finset.sum_apply]
  exact sum_congr rfl (fun _ _ => read j)

end WilliamsSSE.Paper.SignGyration
end
