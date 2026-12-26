import Paper.HeadReadback

/-! # Final output and answer of a finite local computation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open ShortLag (digits)
variable {R : Type} {k m n t x : ℕ} {M : Device R k} {u v : Point R k}

def positive (D : Program R k) : Program R k :=
  { D with answer := fun q => !(D.answer q) }

theorem positive_path {D : Program R k} {a b : Frame R k} (z : Path D n t a b) :
    Path (positive D) n t a b := by
  induction z with
  | nil h => exact .nil h
  | cons h e _ ih => exact .cons h e ih

theorem output_run (r : Track M m t (M.start x) v) (h : M.step v = none) :
    let D := positive (compile M)
    let H := (stream x).length + t
    ∃ a, Path D (H+1) (2*(H+1)) (D.start (stream x)) a ∧ D.step a = none ∧
      a.input = [] ∧ (a.work 0).contents = stream (v.2 0) ∧
      (D.answer a.state = true ↔ v.2 0 ≠ 0) := by
  refine ⟨finalFrame v,positive_path (exact_run r h),rfl,rfl,output_digits _,?_⟩
  change (!decide (v.2 0 = 0)) = true ↔ _
  simp

theorem stream_le (x : ℕ) : (stream x).length ≤ digits x := by
  by_cases e : x = 0
  · subst x
    rw [stream,if_pos rfl]
    exact Nat.zero_le _
  exact (stream_length e).le

theorem digits_le (x : ℕ) : digits x ≤ (stream x).length+1 := by
  by_cases e : x = 0
  · subst x
    rw [stream,if_pos rfl]
    decide
  rw [stream_length e]; omega

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
