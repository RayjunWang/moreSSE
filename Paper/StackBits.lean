import Paper.StackAuxiliary

/-! # Bit length of a list of bounded fields -/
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

theorem length_bound {m l : ℕ} {s : List ℕ} (h : Low m s) (p : m≤2^l) :
    pack s < 2^(3*(l+1)*s.length) := by
  induction s with
  | nil => simp [pack]
  | cons x s ih =>
    obtain ⟨v,w⟩ := low_cons.mp h
    have d : digits x≤l+1 := by
      apply Nat.succ_le_succ
      by_cases e : x=0
      · simp [e]
      exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((Nat.pow_log_le_self 2 e).trans (v.trans p))
    rw [pack,List.length_cons,Nat.mul_succ,Nat.add_comm,pow_add]
    exact (Binary.push_bounds x (pack s)).2.trans_le
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ d)) (ih w))

theorem size_stacks (a : Small n M) (z : Small n (fun x => 2^H x))
    (q : Live M H → List ℕ) (v : ∀ r, Low (M r.x) (q r))
    (h : ∀ r, (q r).length≤H r.x) :
    Small (n ∘ Live.x) (fun r => pack (q r)) := by
  obtain ⟨P,b⟩ := a
  obtain ⟨Q,w⟩ := z
  refine ⟨C 3*(P+1)*Q,fun r => ?_⟩
  have y := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (w r.x)
  simp only [Function.comp_apply,eval_mul,eval_add,eval_one,eval_C]
  exact (length_bound (v r) (b r.x)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ((h r).trans y)))

theorem live_bounds (a : Small n M) (z : Small n (fun x => 2^H x)) :
    Safe (n ∘ Live.x) (inputs M H) := by
  have p := size_stacks a z (fun r => r.i::r.s) Live.control
    (fun r => (Nat.le_add_right ..).trans r.room)
  have q := size_stacks a z Live.e Live.env (fun r => (Nat.le_add_left ..).trans r.room)
  have h := a.after (Live.x (M:=M) (H:=H))
  exact ((Safe.empty _).cons (h.pair (q.pair (h.mono Live.value)))).cons p

end Bit

end WilliamsSSE.Paper.Machine
end
