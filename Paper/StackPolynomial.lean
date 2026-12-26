import Paper.StackNext

/-! # Uniform selection of the register bound -/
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

theorem Easy.polynomial (h : Easy n s f) (P : Polynomial ℕ) :
    Easy n s fun x => P.eval (f x) := by
  induction P using Polynomial.induction_on' with
  | add p q i j => exact (i.add j).congr fun _ => (eval_add ..).symm
  | monomial k m =>
    have a : Easy n s (fun x => f x^k) := by
      clear m
      induction k with
      | zero => exact (lit 1).congr fun _ => (pow_zero _).symm
      | succ k ih => exact (ih.mul h).congr fun _ => (pow_succ ..).symm
    exact ((lit m).mul a).congr fun _ => by rw [eval_monomial]

theorem implement (p : Term) (P : Polynomial ℕ) (z : Small n f) (read : Easy n [f] n)
    (h : ∀ x, Run (2^P.eval (n x)) [] p (f x) (g x)) : Work n [f] [g] := by
  let Q := (cost p).comp P
  let H := fun x => (cost p).eval (P.eval (n x))
  let M := fun x => 2^P.eval (n x)+program p+400
  have height : Small n (fun x => 2^H x) :=
    ⟨Q,fun x => by rw [show Q=(cost p).comp P from rfl,eval_comp]⟩
  have value : Easy n [f] (fun x => 2^P.eval (n x)) :=
    (Easy.lit 2).power (read.polynomial P) ⟨P,fun _ => le_rfl⟩
  have code : Easy n [f] M := (value.add (.lit (program p))).add (.lit 400)
  have first := (Easy.lit (pack [program p])).both
    (code.pair ((Easy.lit 0).pair (Easy.here z))) ((Safe.empty _).cons z)
  have body := interpreter (v:=program p) code.bound height (f:=f) (g:=g)
    (fun x => closed (Nat.le_add_left ..) ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) (h x))
  have k := code.bound.pair ((Small.const 0).pair
    (value.bound.mono (f:=g) (fun x => (h x).out)))
  have finish : Work n [fun _ => 0,fun x => pair (M x) (pair 0 (g x))] [g] := by
    apply Easy.only _ (((Safe.empty _).cons k).cons (.const _))
    exact ((Easy.here k).next _).right.right.congr fun _ => by simp
  exact (first.thenDo body).thenDo finish

end Bit

end WilliamsSSE.Paper.Machine
end
