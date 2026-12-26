import Paper.TimeBoundary

/-! # Division, square roots and projections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Quick

theorem div (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => f x/g x := by
  refine p.boundary (fun _ => Nat.div_le_self ..) (fun o _ _ lift i => ?_)
  have b := lift q
  apply (b.ite (i.le (lit 0) (lit 0) (lit 1)) ((i.mul b).le (lift p) (lit 0) (lit 1))).congr
  intro y
  by_cases w : g (o y)=0
  · simp [w]
  simp [w,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero w)]

theorem mod (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => f x%g x := by
  refine (p.sub (q.mul (p.div q))).congr fun x => ?_
  have w := Nat.mod_add_div (f x) (g x)
  omega

theorem sqrt (p : Quick n s f) : Quick n s fun x => Nat.sqrt (f x) := by
  refine p.boundary (fun _ => Nat.sqrt_le_self _) (fun o _ _ lift i => ?_)
  exact ((i.mul i).le (lift p) (lit 0) (lit 1)).congr fun y => by simp [Nat.le_sqrt]

theorem pair (p : Quick n s f) (q : Quick n s g) : Quick n s fun x => Nat.pair (f x) (g x) :=
  p.inc.le q ((q.mul q).add p) (((p.mul p).add p).add q)

theorem fst (p : Quick n s f) : Quick n s fun x => (f x).unpair.1 := by
  have q := p.sqrt
  have t := p.sub (q.mul q)
  apply (t.inc.le q t q).congr
  intro x
  dsimp [Nat.unpair]
  split <;> split <;> omega

theorem snd (p : Quick n s f) : Quick n s fun x => (f x).unpair.2 := by
  have q := p.sqrt
  have t := p.sub (q.mul q)
  apply (t.inc.le q q (t.sub q)).congr
  intro x
  dsimp [Nat.unpair]
  split <;> split <;> omega

end Quick

end WilliamsSSE.Paper.Fast
end
