import Paper.TapeFold

/-! # Binary arithmetic by repeated unit updates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Easy

theorem add (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => f x+g x :=
  q.fold (u:=fun x i => f x+i) p (p.bound.add q.bound) (fun _ _ h => Nat.add_le_add_left h _)
    (fun _ a _ => a.inc)

theorem sub (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => f x-g x :=
  q.fold (u:=fun x i => f x-i) p p.bound (fun _ _ _ => Nat.sub_le ..)
    (fun _ a _ => a.dec.congr fun _ => Nat.sub_sub ..)

theorem mul (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => f x*g x :=
  q.fold (u:=fun x i => f x*i) ((lit 0).congr fun _ => (Nat.mul_zero _).symm)
    (p.bound.mul q.bound) (fun _ _ h => Nat.mul_le_mul_left _ h)
    (fun h a _ => (a.add (p.inside h)).congr fun _ => (Nat.mul_succ ..).symm)

theorem power (p : Easy n s f) (q : Easy n s g)
    (b : Small n fun x => f x^g x) : Easy n s fun x => f x^g x := by
  refine q.fold (u:=fun x i => f x^i) ((lit 1).congr fun _ => (pow_zero _).symm)
    (b.add (.const 1)) ?_
    (fun h a _ => (a.mul (p.inside h)).congr fun _ => (pow_succ ..).symm)
  intro x i h
  by_cases w : f x=0
  · cases i <;> simp [w]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero w) h).trans (Nat.le_succ _)

theorem eq (p : Easy n s f) (q : Easy n s g) (e : Easy n s a) (v : Easy n s b) :
    Easy n s fun x => if f x=g x then a x else b x := by
  apply (((p.sub q).add (q.sub p)).ite e v).congr
  intro x
  split <;> split <;> omega

theorem le (p : Easy n s f) (q : Easy n s g) (e : Easy n s a) (v : Easy n s b) :
    Easy n s fun x => if f x≤g x then a x else b x := by
  apply ((p.sub q).ite e v).congr
  intro x
  split <;> split <;> omega

end Easy

end Bit

end WilliamsSSE.Paper.Machine
end
