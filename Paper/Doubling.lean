import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Doubling bounds for finite abelian groups

Two uses of the same estimate. The kernel of a power stabilizes in
logarithmically many steps. A stream of generators can be reduced to
a short list without changing the generated subgroup.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Growth
variable {G : Type*} [AddGroup G] [Finite G] {H K : AddSubgroup G}

theorem twice (e : H ≤ K) (a : H ≠ K) : 2 * Nat.card H ≤ Nat.card K := by
  have v : Nat.card H < Nat.card K :=
    lt_of_not_ge (fun h => a (AddSubgroup.eq_of_le_of_card_ge e h))
  obtain ⟨m,w⟩ := AddSubgroup.card_dvd_of_le e
  have h : 2 ≤ m := by
    by_contra! p
    have q : m = 0 ∨ m = 1 := by omega
    rcases q with rfl|rfl <;> simp [w] at v
  rw [mul_comm,w]
  exact Nat.mul_le_mul_left _ h

theorem upper (H : AddSubgroup G) : Nat.card H ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=fun a => a ∈ H))

variable (f : G →+ G)

def kernel : ℕ → AddSubgroup G
  | 0 => ⊥
  | t+1 => (kernel t).comap f

omit [Finite G] in
theorem member (n : ℕ) (x : G) : x ∈ kernel f n ↔ f^[n] x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ t ih => exact ih (f x)

omit [Finite G] in
theorem rises (n : ℕ) : kernel f n ≤ kernel f (n+1) := by
  intro x h
  rw [member] at *
  rw [Function.iterate_succ_apply',h,map_zero]

omit [Finite G] in
theorem station (k : ℕ) (h : kernel f k = kernel f (k+1)) :
    ∀ n, kernel f n ≤ kernel f k := by
  intro n
  induction n with
  | zero => rw [kernel]; exact bot_le
  | succ n ih =>
    intro x hx
    exact (show kernel f (k+1) ≤ kernel f k from h.ge) (ih (show f x ∈ kernel f n from hx))

theorem increasing (n : ℕ) (h : kernel f n ≠ kernel f (n+1)) :
    2^(n+1) ≤ Nat.card (kernel f (n+1)) := by
  have c := twice (rises f n) h
  rw [pow_succ']
  apply le_trans _ c
  apply Nat.mul_le_mul_left
  induction n with
  | zero => rw [pow_zero]; exact Nat.card_pos
  | succ n ih =>
    have e : kernel f n ≠ kernel f (n+1) := by
      intro eq
      apply h
      simp only [kernel]
      exact congrArg (fun H : AddSubgroup G => H.comap f) eq
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (ih e (twice (rises f n) e))).trans (twice (rises f n) e)

theorem stabilize {k : ℕ} (h : Nat.card G ≤ 2^k) (n : ℕ) (x : G) (a : f^[n] x = 0) :
    f^[k] x = 0 := by
  have e : kernel f k = kernel f (k+1) := by
    by_contra q
    have u := (increasing f k q).trans ((upper _).trans h)
    rw [pow_succ] at u
    have v : 0 < 2^k := pow_pos (by decide) _
    omega
  exact (member f k x).mp (station f k e n ((member f n x).mpr a))

theorem denominator {b r k : ℕ} [NeZero b] (h : r * Nat.clog 2 b ≤ k)
    (s : (Fin r → ZMod b) →+ (Fin r → ZMod b)) (n : ℕ) (x : Fin r → ZMod b)
    (e : s^[n] x = 0) : s^[k] x = 0 := by
  apply stabilize s _ n x e
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) h)
  rw [mul_comm r,pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) b) _

end WilliamsSSE.Paper.Growth
