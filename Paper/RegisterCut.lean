import Paper.RegisterAgrees

/-! # Truncated arithmetic including powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

theorem Can.minimum (s : Can Γ f) (t : Can Γ g) : Can Γ (fun x => min (f x) (g x)) :=
  ((s.le t).ite s t).congr fun _ => (min_def ..).symm

theorem mul_cut (x y k : ℕ) : min (min x k * y) k = min (x*y) k := by
  by_cases h : x ≤ k
  · rw [min_eq_left h]
  rw [min_eq_right (le_of_not_ge h)]
  by_cases z : y=0
  · simp [z]
  have r := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero z)
  rw [min_eq_right r,min_eq_right (r.trans (Nat.mul_le_mul_right _ (le_of_not_ge h)))]

theorem Can.cut_pow (p : Can Γ f) (q : Can Γ g) (s : Can Γ a) :
    Can Γ (fun x => min (f x^g x) (a x)) := by
  refine q.fold (u:=fun x i => min (f x^i) (a x))
    (((Can.lit 1).minimum s).congr fun _ => by rw [pow_zero]) ⟨_,s.bound,fun _ _ _ => min_le_right ..⟩ ?_
  intro Y Δ v i _ _ h
  exact ((h.mul (p.pull v)).minimum (s.pull v)).congr fun _ => by rw [mul_cut,pow_succ]

theorem Can.cut_op (p : Can Γ f) (q : Can Γ g) (s : Can Γ a) (o : Op) :
    Can Γ (fun x => min (o.apply (f x) (g x)) (a x)) := by
  cases o with
  | add => exact (p.add q).minimum s
  | sub => exact (p.sub q).minimum s
  | mul => exact (p.mul q).minimum s
  | div => exact (p.div q).minimum s
  | mod => exact (p.mod q).minimum s
  | pow => exact p.cut_pow q s
  | pair => exact (p.pair q).minimum s
  | left => exact p.left.minimum s
  | right => exact p.right.minimum s

end WilliamsSSE.Paper.Machine
end
