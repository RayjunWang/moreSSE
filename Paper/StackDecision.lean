import Paper.StackPolynomial
import Paper.BinaryDecision

/-! # Deterministic space and time bounds in the actual binary input length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}
variable {M H : X → ℕ} {p : Term}
open Nat (pair)
open ShortLag (digits)

open Binary (code size Instances)

theorem input_length (a : Instances) : size a < digits (code a) ∧
    digits (code a) ≤ 6*size a+4 := by
  have h := Binary.bounds a
  have v : code a ≠ 0 := Nat.ne_of_gt ((pow_pos (by decide) _).trans_le h.1)
  have q := (Nat.le_log_iff_pow_le (by decide : 1<2) v).mpr h.1
  have z := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_log_le_self 2 v).trans_lt h.2)
  exact ⟨Nat.lt_succ_of_le q,z⟩

theorem growing (P : Polynomial ℕ) {x y : ℕ} (v : x≤y) : P.eval x≤P.eval y := by
  induction P using Polynomial.induction_on' with
  | add p q a b => rw [eval_add,eval_add];exact Nat.add_le_add a b
  | monomial k m =>
    rw [eval_monomial,eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)

theorem sse_machine :
    ∃ (R : Type) (_ : Fintype R) (k : ℕ) (D : Device R k) (P : Polynomial ℕ),
    ∀ A B : WilliamsSSE.Square,
      let input := code (A,B)
      let L := P.eval (digits input)
      ∃ t : ℕ, ∃ o : Point R k, Track D (2^L-1) t (D.start input) o ∧
        D.step o=none ∧ (WilliamsSSE.SSE A B ↔ o.2 0=0) ∧ t<2^L := by
  obtain ⟨f,⟨u,C,v⟩,e⟩ := Binary.polynomial_space
  have b : Small size code := Binary.input.bound
  have read : Easy size [code] size :=
    (Easy.here b).head.congr fun _ => Binary.head_push ..
  have h := implement u C b read (g:=f) v
  obtain ⟨R,q,k,D,P,w⟩ := h.compute b
  refine ⟨R,q,k,D,P,fun A B => ?_⟩
  obtain ⟨t,o,r,y,j,l⟩ := w (A,B)
  have a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (growing P (input_length (A,B)).1.le)
  exact ⟨t,o,r.mono (Nat.sub_le_sub_right a _),y,(e (A,B)).trans (by rw [j]),l.trans_le a⟩

end Bit

end WilliamsSSE.Paper.Machine
end
