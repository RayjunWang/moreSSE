import Paper.BinaryReader
import Paper.FormatPair

/-! # Testing an individual field in bounded space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {X Y : Type} {Γ : View X} {Δ : View Y} {a b : X → ℕ}

theorem length_eq (a : ℕ) : digits a = if a=0 then 1 else levels a := by
  split
  · subst a
    rfl
  · rename_i h
    exact le_antisymm (Nat.log_lt_of_lt_pow h (level_low _)) (level_iff.mpr (fits _))

theorem access_digits (p : Can Γ a) : Can Γ (fun x => digits (a x)) :=
  (p.zero.ite (.lit 1) p.levels).congr fun _ => (length_eq _).symm

theorem short_digits (p : Can Γ a) : Short Γ (fun x => digits (a x)) := by
  apply (p.length.add (.const 1)).mono
  intro x
  rw [length_eq]
  split <;> omega

theorem access_push (p : Can Γ a) (q : Can Γ b) :
    Can Γ fun x => push (a x) (b x) := by
  have d := (Can.lit 2).power (access_digits p) (short_digits p)
  exact d.mul ((Can.lit 1).add ((Can.lit 2).mul (p.add (d.mul q))))

theorem field_test (p : Can Γ a) : Test Γ fun x => FieldOK (a x) :=
  (access_push (head_access p) (tail_access p)).eq p

theorem prefix_test (p : Can Γ a) (q : Can Γ b) :
    Test Γ fun x => Prefix (a x) (b x) := by
  unfold Prefix
  apply p.all_lt
  intro Y Δ v i u _
  exact field_test (drop_access (q.pull v) u)

end WilliamsSSE.Paper.Machine.Binary.Format
end
