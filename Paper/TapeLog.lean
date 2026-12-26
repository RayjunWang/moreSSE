import Paper.TapeCap
import Paper.BinaryPrefix

/-! # Locating the end of a binary field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

open ShortLag (digits)

theorem log_test (x i : ℕ) :
    min (2^(i+1)) (x+1) ≤ x ↔ i+1≤Nat.log 2 x := by
  by_cases h : x=0
  · simp [h]
  rw [Nat.le_log_iff_pow_le (by decide) h]
  omega

theorem Easy.log (p : Easy n s f) : Easy n s fun x => Nat.log 2 (f x) := by
  refine p.boundary (fun _ => Nat.log_le_self ..) (fun h i => ?_)
  have k := p.inside (d:=f) (u:=segment fun x => Nat.log 2 (f x)) h
  apply (((lit 2).cap i.inc k.inc).le k (lit 0) (lit 1)).congr
  intro y
  simp only [log_test,Function.comp_apply,base]

theorem Easy.block (p : Easy n s f) : Easy n s fun x => 2^digits (f x) := by
  refine (lit 2).power p.log.inc (((p.bound.add (.const 1)).mul (.const 2)).mono ?_)
  intro x
  by_cases e : f x=0
  · simp [e,digits]
  rw [digits,pow_succ]
  exact Nat.mul_le_mul_right _ ((Nat.pow_log_le_self 2 e).trans (Nat.le_succ _))

theorem Easy.push (p : Easy n s f) (q : Easy n s g) :
    Easy n s fun x => Binary.push (f x) (g x) :=
  p.block.mul ((lit 1).add ((lit 2).mul (p.add (p.block.mul q))))

end Bit

end WilliamsSSE.Paper.Machine
end
