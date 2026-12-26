import Paper.RegisterCount

/-! # The evaluation of a program with bounded registers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m t k l d x y z : ℕ} {a b c : Result} {E : Env} {e : Tape}

theorem Run.evaluates {p : Term} (v : Run (2^m) E p x y) :
    ∀ t e, Fits (2^m) t E e → Valid (2^m) (t+p.usage.eval m) (p.eval e x) y := by
  induction v with
  | input | lit =>
    intro t e _
    simp only [Term.usage,eval_one,Term.eval]
    exact .one .. 
  | binary o _ _ _ a b =>
    intro t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc]
    exact Valid.bin o ((a t e g).mono (by omega)) ((b t e g).mono (by omega))
  | yes _ _ a b =>
    intro t e g
    have v := a t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc,v.1,if_true]
    exact Valid.pair (v.mono (by omega)) ((b t e g).mono (by omega))
  | no _ k _ a b =>
    intro t e g
    have v := a t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc,v.1,if_neg k]
    exact Valid.pair (v.mono (by omega)) ((b t e g).mono (by omega))
  | bind _ _ a b =>
    intro t e g
    have v := a t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc,v.1]
    exact Valid.pair (v.mono (by omega)) ((b t e g).mono (by omega))
  | @loop E x d p q r u h _ _ a b c =>
    intro t e g
    have v := a t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc,v.1]
    exact Valid.loop (u:=u) (v.mono (by omega)) h.out
      ((b t e g).mono (by omega)) (fun i hi => (c i hi t e g).mono (by omega))
  | ask _ r _ a =>
    intro t e g
    have v := a t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc,v.1]
    exact v.pair ((g.read r).mono (by omega))
  | outer _ a =>
    intro t e g
    simp only [Term.usage,eval_add,eval_one,Term.eval,← add_assoc]
    exact (a t _ g.tail).next
  | @table E x d i y p q r T empty _ _ cap _ out a b c =>
    intro t e g
    have v := a t e g
    have w := b t e g
    have n := table_calls (k:=r.usage.eval m) (x:=x) (f:=r.eval) g empty c _ le_rfl i y out
    have l : d ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
    have z := Nat.mul_le_mul_right (r.usage.eval m) (Nat.add_le_add_right l 1)
    simp only [Term.usage,eval_add,eval_mul,eval_X,eval_one,Term.eval,← add_assoc,v.1,w.1]
    exact Valid.three (v.mono (by omega)) (w.mono (by omega)) (n.mono (by omega))

end WilliamsSSE.Paper.Machine
end
