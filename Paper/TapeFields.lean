import Paper.TapeLog

/-! # Reading and removing the first self-delimiting field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem width_le (x : ℕ) : 2^x.factorization 2 ≤ x+1 := by
  by_cases h : x=0
  · simp [h]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.ordProj_dvd x 2)).trans (Nat.le_succ _)

theorem valuation_test {x : ℕ} (h : x≠0) (i : ℕ) :
    x % min (2^i) (x+1) = 0 ↔ i≤x.factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization h]
  by_cases e : 2^i≤x+1
  · rw [min_eq_left e,Nat.dvd_iff_mod_eq_zero]
  rw [min_eq_right (by omega),Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  exact iff_of_false h (fun k => e ((Nat.le_of_dvd (Nat.pos_of_ne_zero h) k).trans (Nat.le_succ _)))

theorem Easy.valuation (p : Easy n s f) :
    Easy n s fun x => (f x).factorization 2 := by
  refine p.boundary (fun x => ?_) (fun h i => ?_)
  · have a := width_le (f x)
    have b := Nat.lt_two_pow_self (n:=(f x).factorization 2)
    omega
  have k := p.inside (d:=f) (u:=segment fun x => (f x).factorization 2) h
  have w := k.mod ((lit 2).cap i.inc k.inc)
  apply (k.ite (lit 1) (w.ite (lit 0) (lit 1))).congr
  intro y
  change (if f y.1=0 then 1 else
    if f y.1 % min (2^(tick y+1)) (f y.1+1) = 0 then 0 else 1) = _
  by_cases u : f y.1=0
  · simp [u]
  simp [u,valuation_test u]

theorem Easy.width (p : Easy n s f) : Easy n s fun x => Binary.width (f x) :=
  (lit 2).power p.valuation ((p.bound.add (.const 1)).mono fun _ => width_le _)

theorem Easy.head (p : Easy n s f) : Easy n s fun x => Binary.head (f x) :=
  ((p.div p.width).div (lit 2)).mod p.width

theorem Easy.tail (p : Easy n s f) : Easy n s fun x => Binary.tail (f x) :=
  ((p.div p.width).div (lit 2)).div p.width

end Bit

end WilliamsSSE.Paper.Machine
end
