import Paper.TimeSubtract

/-! # Polynomial time for products, short powers and comparisons -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem productColumn (x y : ℕ) :
    (if y%2=0 then 2*(x*(y/2)) else 2*(x*(y/2))+x)=x*y := by
  have a : x*y=x*(2*(y/2)+y%2) := by rw [Nat.div_add_mod]
  rw [a,mul_add,mul_left_comm x 2]
  split
  next h => simp [h]
  next h => simp [show y%2=1 by omega]

namespace Quick

theorem mul (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => f x*g x := by
  let u := fun x (i : ℕ) => f x*(g x/2^i)
  refine (q.size.descend (small_size q.bound) (u:=u) ?_ (p.bound.mul q.bound)
    (fun x i _ => Nat.mul_le_mul_left _ (Nat.div_le_self ..)) ?_).congr
    (fun x => by simp [u])
  · exact (lit 0).congr fun _ => by simp [u,emptyTop (le_refl _)]
  intro lift a i t
  refine (((lift q).right i t).low.ite a.twice (a.twice.add (lift p))).congr fun y => ?_
  simp only [u,halfAt]
  exact productColumn ..

theorem power (p : Quick n s f) (q : Quick n s g)
    (t : Tiny n g) : Quick n s fun x => f x^g x := by
  refine q.fold t (u:=fun x i => f x^i) ((lit 1).congr fun _ => (pow_zero _).symm)
    ((t.power p.bound).add (.const 1)) ?_
    (fun h a _ => (a.mul (p.inside h)).congr fun _ => (pow_succ ..).symm)
  intro x i h
  by_cases w : f x=0
  · cases i <;> simp [w]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero w) h).trans (Nat.le_succ _)

theorem eq (p : Quick n s f) (q : Quick n s g) (e : Quick n s a) (v : Quick n s b) :
    Quick n s fun x => if f x=g x then a x else b x := by
  apply (((p.sub q).add (q.sub p)).ite e v).congr
  intro x
  split <;> split <;> omega

theorem le (p : Quick n s f) (q : Quick n s g) (e : Quick n s a) (v : Quick n s b) :
    Quick n s fun x => if f x≤g x then a x else b x := by
  apply ((p.sub q).ite e v).congr
  intro x
  split <;> split <;> omega

end Quick

end WilliamsSSE.Paper.Fast
end
