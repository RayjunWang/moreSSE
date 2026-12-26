import Paper.TapeOutput

/-! # Capped exponentiation with a bounded intermediate product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem min_times (x y z : ℕ) :
    min (min x z*y) z = min (x*y) z := by
  rcases Nat.eq_zero_or_pos y with rfl|v
  · simp
  rcases le_total x z with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,min_eq_right (Nat.le_mul_of_pos_right _ v),
    min_eq_right (h.trans (Nat.le_mul_of_pos_right _ v))]

theorem Easy.cap (p : Easy n s a) (q : Easy n s b) (w : Easy n s f) :
    Easy n s fun x => min (a x^b x) (f x) := by
  refine q.fold (u:=fun x i => min (a x^i) (f x)) ?_
    w.bound (fun _ _ _ => min_le_right ..) (fun h v _ => ?_)
  · exact ((lit 1).le w (lit 1) w).congr fun _ => by simp [min_def]
  · have k := v.mul (p.inside h)
    have r := w.inside (d:=b) (u:=fun x i => min (a x^i) (f x)) h
    apply (k.le r k r).congr
    intro y
    rw [← min_def]
    dsimp [prev,after,base]
    rw [min_times,pow_succ]

end Bit

end WilliamsSSE.Paper.Machine
end
