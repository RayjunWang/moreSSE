import Paper.ProductAtom
import Paper.BitBudget

/-! # Statistical extraction on batches, with their public seeds retained -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable [Nonempty X]

def slackError (r : ℕ) : ℚ := 3 / (2:ℚ)^r

theorem empty_output (v : X → Vec n) (e : k = 0) (T : Mask n k → Vec k → ℚ) :
    avg (fun D => avg (fun x => T D (toe D (v x)))) = avg (fun D => avg (T D)) := by
  subst k
  have f (D) (y : Vec 0) : T D y = T D 0 := congrArg _ (Subsingleton.elim _ _)
  apply avg_congr
  intro D
  have g : T D = fun _ => T D 0 := funext (f _)
  rw [g,avg_const,avg_const]

variable (u : X → ℕ) (r : ℕ)

theorem smoothed (v : Batch r X → Vec n) (hr : 0 < r) (a : ∀ x, u x ≤ r)
    (p : ∀ x, Atom v x ≤ 1 / (2:ℚ)^(∑ j, u (x j)))
    (T : Mask n (width r u) → Vec (width r u) → ℚ) (t : ∀ D, test (T D)) :
    |avg (fun D => avg (fun x => T D (toe D (v x)))) - avg (fun D => avg (T D))| ≤
      slackError r := by
  by_cases h : width r u = 0
  · rw [empty_output v h,sub_self,abs_zero]
    unfold slackError
    positivity
  have q (x : Batch r X) (g : Typical r u x) :
      Atom v x ≤ 1 / (2:ℚ)^(width r u + 2*r) :=
    (p x).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (slack u x (Nat.pos_of_ne_zero h) g)))
  exact (leftover _ v _ q T t).trans ((add_le_add le_rfl (tail u a hr)).trans_eq
    (by unfold slackError; ring))

variable [Nonempty Y]
theorem smoothed_with_info (v : Batch r X → Y → Vec n) (hr : 0 < r) (a : ∀ x, u x ≤ r)
    (p : ∀ x y, Atom (v x) y ≤ 1 / (2:ℚ)^(∑ j, u (x j)))
    (T : Batch r X → Mask n (width r u) → Vec (width r u) → ℚ)
    (t : ∀ x D, test (T x D)) :
    |avg (fun x => avg (fun D => avg (fun y => T x D (toe D (v x y))))) -
       avg (fun x => avg (fun D => avg (T x D)))| ≤ slackError r := by
  let b := fun x => hit (¬Typical r u x)
  have q (x : Batch r X) :
      |avg (fun D => avg (fun y => T x D (toe D (v x y)))) - avg (fun D => avg (T x D))| ≤
        2 / (2:ℚ)^r + b x := by
    have u₀ : 0 ≤ 2/(2:ℚ)^r := by positivity
    by_cases h : width r u = 0
    · rw [empty_output _ h,sub_self,abs_zero]
      exact add_nonneg u₀ (hit_bounds _).1
    by_cases g : Typical r u x
    · refine (no_loss (v x) r ?_ _ (t x)).trans (le_add_of_nonneg_right (hit_bounds _).1)
      intro y
      exact (p x y).trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (slack u x (Nat.pos_of_ne_zero h) g)))
    have a : ∀ D, test (fun y => T x D (toe D (v x y))) := fun D y => t x D _
    have c := avg_range fun D => avg_range (a D)
    have d := avg_range fun D => avg_range (t x D)
    have m : b x = 1 := hit_pos g
    rw [m,abs_le]
    constructor <;> linarith
  rw [← avg_sub]
  apply (avg_abs_le _).trans
  have j := avg_le q
  rw [avg_add,avg_const] at j
  exact j.trans ((add_le_add le_rfl (tail u a hr)).trans_eq (by unfold slackError; ring))

end SSEID.Hill
end
