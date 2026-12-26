import Paper.TimeDown

/-! # Addition by synchronized prefix scans -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem emptyTop {x i : ℕ} (a : x.size ≤ i) : x/2^i=0 :=
  Nat.div_eq_of_lt (Nat.size_le.mp a)

theorem halfAt (x i : ℕ) : x/2^(i+1)=x/2^i/2 := by
  rw [pow_succ,Nat.div_div_eq_div_mul]

theorem Quick.add (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => f x+g x := by
  have v := small_size q.bound
  have r := p.size.small_add q.size v
  let u := fun x (i : ℕ) => f x/2^i+g x/2^i
  refine (r.descend ((small_size p.bound).add v) (u:=u) ?_ (p.bound.add q.bound)
    (fun x i _ => Nat.add_le_add (Nat.div_le_self ..) (Nat.div_le_self ..)) ?_).congr
    (fun x => by simp [u])
  · refine (lit 0).congr fun x => ?_
    simp [u,emptyTop (Nat.le_add_right (f x).size (g x).size),
      emptyTop (Nat.le_add_left (g x).size (f x).size)]
  intro lift a i t
  refine ((a.twice.addBit ((lift p).right i t)).addBit
    ((lift q).right i t)).congr fun y => ?_
  simp only [u,halfAt]
  omega

end WilliamsSSE.Paper.Fast
end
