import Paper.HeadEdits

/-! # Exactly two tape moves suffice for each push -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}
variable {w : Bank k} {f : Fin (k+1)} {g : Bool}

theorem push_works (p : Inside n (stored (Function.update w f (top g (w f))))) :
    Works n (push f g (view (stored w) f)) w (Function.update w f (top g (w f))) := by
  rw [visible,push]
  rw [← push_tag]
  by_cases h : top g (w f) = 0
  · rw [if_pos (blank.mpr h)]
    have a : top g (w f) = w f := by unfold top at *; omega
    rw [a,Function.update_eq_self] at p ⊢
    exact Works.none p
  rw [if_neg (mt blank.mp h)]
  have r : enc (top g (w f)) = addCell (enc (w f)) (tag (top g (w f))) := by
    rw [enc_add h,(Explicit.undo g (w f)).2]
  rw [stored_at,r] at p
  constructor
  · intro i
    have b := p i
    by_cases q : i=f
    · subst i
      simp only [Function.update_self] at b
      simp only [change,update,Function.update_self]
      exact b
    simpa only [Function.update_of_ne q,change,update] using b
  rw [stored_at,r]
  simp only [change,update,Function.update_self,Function.update_idem]
  rw [← enc_read,← write_after]
  rfl

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
