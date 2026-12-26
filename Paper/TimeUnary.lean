import Paper.TimeLength

/-! # Short counters and repeated shifts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Quick

theorem small_add (p : Quick n s f) (q : Quick n s g) (t : Tiny n g) : Quick n s fun x => f x+g x :=
  q.fold t (u:=fun x i => f x+i) p (p.bound.add q.bound) (fun _ _ h => Nat.add_le_add_left h _)
    (fun _ a _ => a.inc)

theorem small_sub (p : Quick n s f) (q : Quick n s g) (t : Tiny n g) : Quick n s fun x => f x-g x :=
  q.fold t (u:=fun x i => f x-i) p p.bound (fun _ _ _ => Nat.sub_le ..)
    (fun _ a _ => a.dec.congr fun _ => Nat.sub_sub ..)

theorem right (p : Quick n s f) (q : Quick n s g) (t : Tiny n g) :
    Quick n s fun x => f x/2^g x := by
  refine q.fold t (u:=fun x i => f x/2^i) (p.congr fun _ => by simp) p.bound
    (fun _ _ _ => Nat.div_le_self ..) (fun h a _ => a.half.congr fun y => ?_)
  simp [prev,after,Nat.div_div_eq_div_mul,pow_succ]

theorem left (p : Quick n s f) (q : Quick n s g) (t : Tiny n g) :
    Quick n s fun x => f x*2^g x := by
  refine q.fold t (u:=fun x i => f x*2^i) (p.congr fun _ => by simp) (p.bound.mul t.bound)
    (fun _ _ r => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) r))
    (fun h a _ => a.twice.congr fun y => ?_)
  simp [prev,after,pow_succ,mul_comm,mul_left_comm]

theorem addBit (p : Quick n s f) (q : Quick n s g) :
    Quick n s fun x => f x+g x%2 :=
  p.small_add q.low ((Tiny.const 1).mono fun _ => by omega)

theorem subBit (p : Quick n s f) (q : Quick n s g) :
    Quick n s fun x => f x-g x%2 :=
  p.small_sub q.low ((Tiny.const 1).mono fun _ => by omega)

end Quick

end WilliamsSSE.Paper.Fast
end
