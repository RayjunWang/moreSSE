import Paper.ReadableBranch
import Mathlib.Data.Nat.Log

/-! # A short counter for powers of two -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

def levels (a : ℕ) := Nat.clog 2 (a+1)

theorem level_iff {a k : ℕ} : levels a ≤ k ↔ a<2^k :=
  Nat.clog_le_iff_le_pow (by decide)

theorem level_low (a : ℕ) : a < 2^levels a := level_iff.mp le_rfl

theorem level_high (a : ℕ) (p : 0<a) : 2^levels a ≤ 2*a := by
  let l := levels a
  have v : 0<l := Nat.clog_pos (by decide) (by omega)
  have e : 2^(l-1) ≤ a := le_of_not_gt fun h => (not_le.mpr
    (show levels a - 1 < levels a from Nat.sub_lt v Nat.one_pos)) (level_iff.mpr h)
  calc
    _ = 2^((l-1)+1) := congrArg (fun i => 2^i) (Nat.sub_add_cancel v).symm
    _ = 2*2^(l-1) := pow_succ' .. 
    _ ≤ _ := Nat.mul_le_mul_left _ e

theorem Can.levels (p : Can Γ a) : Can Γ (fun x => Machine.levels (a x)) := by
  have t : Inspect Γ (fun x => a x+1) (fun x i => a x<2^i) := by
    intro Y Δ v i q _
    exact ((p.pull v).shr q).zero.congr fun _ => Nat.div_eq_zero_iff_lt (by simp)
  exact (p.add (.lit 1)).least t
    (fun _ => Nat.lt_succ_of_le (level_iff.mpr Nat.lt_two_pow_self))
    (fun x => level_low _) (fun _ _ e => level_iff.mpr e)

theorem Can.upper (p : Can Γ a) : Can Γ (fun x => 2^Machine.levels (a x)) := by
  apply (Can.lit 2).pow p.levels
  apply (((Small.const 2).mul p.bound).add (.const 1)).mono
  intro x
  rcases Nat.eq_zero_or_pos (a x) with h|h
  · simp [h,Machine.levels,Nat.clog_one_right]
  · exact (level_high _ h).trans (Nat.le_add_right ..)

end WilliamsSSE.Paper.Machine
end
