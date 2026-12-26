import Paper.TapeProduct

/-! # Bounded search, division, remainders and square roots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Easy

def segment (f : X → ℕ) (x : X) (i : ℕ) := min i (f x)

theorem boundary (p : Easy n s d) (h : ∀ x, f x≤d x)
    (v : Safe n s → Easy (n ∘ base) (cells s d (segment f)) tick →
      Easy (n ∘ base) (cells s d (segment f))
        fun y => if tick y+1≤f y.1 then 0 else 1) : Easy n s f := by
  suffices Easy n s (fun x => segment f x (d x)) from
    this.congr fun x => min_eq_right (h x)
  refine p.fold (u:=segment f) ((lit 0).congr fun _ => (Nat.zero_min _).symm)
    p.bound (fun _ _ e => (min_le_left ..).trans e) (fun w a b => ?_)
  apply ((v w b).ite b.inc a).congr
  intro y
  unfold prev after segment tick
  split <;> split <;> omega

theorem div (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => f x/g x := by
  refine p.boundary (fun _ => Nat.div_le_self ..) (fun h i => ?_)
  have b := q.inside (d:=f) (u:=segment fun x => f x/g x) h
  apply (b.ite (lit 1) ((i.inc.mul b).le (p.inside h) (lit 0) (lit 1))).congr
  intro y
  dsimp [Function.comp_def,base]
  by_cases w : g y.1=0
  · simp [w]
  simp [w,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero w)]
  rfl

theorem mod (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => f x%g x := by
  refine (p.sub (q.mul (p.div q))).congr fun x => ?_
  have w := Nat.mod_add_div (f x) (g x)
  omega

theorem sqrt (p : Easy n s f) : Easy n s fun x => Nat.sqrt (f x) := by
  refine p.boundary (fun _ => Nat.sqrt_le_self _) (fun h i => ?_)
  apply ((i.inc.mul i.inc).le (p.inside h) (lit 0) (lit 1)).congr
  intro y
  simp [Nat.le_sqrt,base]
  rfl

end Easy

end Bit

end WilliamsSSE.Paper.Machine
end
