import Paper.TimeDescribe
import Paper.BinarySeries

/-! # Self-delimiting integer records in polynomial time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open ShortLag (digits)
open Machine.Binary
open Finset

theorem digits_eq (k : ℕ) : digits k = if k=0 then 1 else k.size := by
  split
  next h => subst k;rfl
  next h =>
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.pow_log_le_self 2 h))
      (Nat.size_le.mpr (fits _))

theorem Can.digits (p : Can Γ f) : Brief Γ (fun x => ShortLag.digits (f x)) := by
  refine ⟨(p.zero.ite (.lit 1) p.size).congr (fun x => (digits_eq _).symm),
    (p.length.add (.const 1)).mono (fun x => ?_)⟩
  rw [digits_eq]
  split <;> omega

theorem count_le (k : ℕ) : k.factorization 2 ≤ k.size := by
  by_cases h : k=0
  · simp [h]
  exact (Nat.lt_size.mpr (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k 2))).le

theorem Can.count (p : Can Γ f) : Brief Γ (fun x => (f x).factorization 2) := by
  refine ⟨?_,p.length.mono (fun x => count_le _)⟩
  apply p.zero.branch
  · exact (Can.lit 0).congr fun x => by simp [x.property]
  let v := Query.incl Γ fun x => f x≠0
  refine (p.sizeBrief.pull v).cut (fun _ => count_le _) ?_
  intro Y Δ w i t u
  have z : Brief Δ i := ⟨t,((p.length.pull v).pull w).mono fun y => Nat.le_of_lt_succ (u y)⟩
  exact (((Can.lit 2).power z).dvd (p.pull (v.comp w))).congr
    fun y => Nat.prime_two.pow_dvd_iff_le_factorization (w y).property

theorem Can.fieldWidth (p : Can Γ f) : Can Γ (fun x => Machine.Binary.width (f x)) :=
  (Can.lit 2).power p.count

theorem Can.push (p : Can Γ f) (q : Can Γ g) :
    Can Γ (fun x => Machine.Binary.push (f x) (g x)) := by
  have t := (Can.lit 2).power p.digits
  exact t.mul ((Can.lit 1).add ((Can.lit 2).mul (p.add (t.mul q))))

end WilliamsSSE.Paper.Fast
end
