import Paper.TimeAddition

/-! # Subtraction with a one-unit offset in the accumulator -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem subtractColumn (a b : ℕ) :
    (if a/2+1-b/2=0 then 0 else 2*(a/2+1-b/2-1)+a%2+1-b%2)=a+1-b := by
  split <;> omega

theorem Quick.sub (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => f x-g x := by
  have v := small_size q.bound
  have r := p.size.small_add q.size v
  let u := fun x (i : ℕ) => f x/2^i+1-g x/2^i
  refine (r.descend ((small_size p.bound).add v) (u:=u) ?_ (p.bound.add (.const 1))
    (fun x i _ => (Nat.sub_le ..).trans
      (Nat.add_le_add (Nat.div_le_self ..) le_rfl)) ?_).dec.congr (fun x => ?_)
  · refine (lit 1).congr fun x => ?_
    simp [u,emptyTop (Nat.le_add_right (f x).size (g x).size),
      emptyTop (Nat.le_add_left (g x).size (f x).size)]
  · intro lift a i t
    refine (a.ite (lit 0) (((a.dec.twice.addBit ((lift p).right i t)).inc).subBit
      ((lift q).right i t))).congr fun y => ?_
    simp only [u,halfAt]
    exact subtractColumn .. 
  simp only [u,pow_zero,Nat.div_one]
  omega

end WilliamsSSE.Paper.Fast
end
