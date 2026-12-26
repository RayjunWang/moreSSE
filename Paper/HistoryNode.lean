import Paper.Tapes

/-!
# Changing the retained state without changing a challenge
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

/-- Postcompose only the state update. The header and challenge are untouched. -/
def post (f : A → B) (v : Node p A) : Node p B where
  D := v.D
  ask := v.ask
  next m y := f (v.next m y)

variable (f : A → B) (P : Public p) (G : Generator p) (v : Node p A)

theorem post_retain (u : Frame p) :
    (post f v).retain u = f (v.retain u) := rfl

theorem post_real (z : Share p) (t : Coins p) :
    (post f v).realNext P G z t = f (v.realNext P G z t) := rfl

theorem post_sample (c : ℕ) (t : Batch p c) :
    (post f v).sample P G c t = (v.sample P G c t).map f := by
  induction c with
  | zero => rfl
  | succ c ih =>
    let u := simulated p P G v.D (position (t 0).1) (t 0).2
    have hd : (post f v).D = v.D := rfl
    have hl : (post f v).label = v.label := rfl
    simp only [Node.sample,hd,hl,post_retain]
    by_cases h : (t 0).1 = v.label u.1
    · rw [if_pos h,if_pos h]
      rfl
    rw [if_neg h,if_neg h]
    exact ih _

end SSEID.Circuit.History
end
