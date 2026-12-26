import Paper.Experiments

/-!
# Explicit alternatives for the asymptotic reduction

The data on the right are specified by the experiments themselves,
including the exact advice sets. This is an unconditional implication
about success probabilities. The circuit bounds and the implication
from one-wayness to one bit of stretch are proved in later modules.
-/
set_option autoImplicit false

namespace SSEID.Protocol
open Codec Binding Game Stretch Rates Filter
noncomputable section
open scoped Classical

variable {s : ℕ → ℕ}
variable (g : ∀ n, BitGen (level n))
local notation "GG" => (fun n => generator (level n) (g n))

/-- One-bit test with advice, at every parameter. -/
theorem choose_test {Z : ℕ → Type}
    (T : ∀ n, Z n → Pad (level n) → ℚ)
    (ε : ℕ → ℚ)
    (h : ∀ n, ∃ z, test (T n z) ∧ ε n = advantage (GG n) (T n z)) :
    ∃ (z : ∀ n, Z n) (U : ∀ n, Single (level n)),
      (∀ n, Focus (g n) (extra (level n)) (T n (z n) ∘ rearrange (level n)) (U n)) ∧
      (∀ n, test (U n)) ∧
      (∀ n, 0 ≤ ε n ∧ ε n ≤ (extra (level n) : ℚ)*advantage (g n) (U n)) := by
  choose z ht he using h
  choose U hu hU hb using fun n => pad_gap _ (g n) (T n (z n)) (ht n)
  refine ⟨z,U,hu,hU,fun n => ?_⟩
  rw [he n]
  exact ⟨abs_nonneg _,hb n⟩

theorem loss {ε : ℕ → ℚ} {U : ∀ n, Single (level n)}
    (h : ∀ n, 0 ≤ ε n ∧ ε n ≤ (extra (level n) : ℚ) * advantage (g n) (U n))
    (hu : Negligible (fun n => (advantage (g n) (U n) : ℝ))) :
    Negligible (fun n => (ε n : ℝ)) := by
  refine (hu.mul poly_extra).of_le (fun n => Rat.cast_nonneg.mpr (h n).1) ?_
  apply Eventually.of_forall
  intro n
  simpa only [Rat.cast_mul,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr (h n).2

/-- A nonnegligible simulation gap would give a nonnegligible one-bit
test obtained by fixing the stated slot and prefix. -/
theorem learning_reduction (E : ∀ n, Learning (level n)) (hs : Poly s) :
    ∃ (z : ∀ n, (E n).Advice (s n)) (U : ∀ n, Single (level n)),
      (∀ n, Focus (g n) (extra (level n))
        ((E n).localTest (GG n) (s n) (z n) ∘ rearrange (level n)) (U n)) ∧
      (∀ n, test (U n)) ∧
      (Negligible (fun n => (advantage (g n) (U n) : ℝ)) →
       Negligible (fun n => ((E n).diff (GG n) (s n) : ℝ))) := by
  obtain ⟨z,U,hf,ht,hb⟩ := choose_test g
    (fun n => (E n).localTest (GG n) (s n)) (fun n => (E n).error (GG n) (s n))
    (fun n => (E n).choose_slot (GG n) (s n))
  refine ⟨z,U,hf,ht,fun h => ?_⟩
  refine (simulation hs (loss g hb h)).of_le (fun n => Rat.cast_nonneg.mpr (abs_nonneg _)) ?_
  apply Eventually.of_forall
  intro n
  have hle := Rat.cast_le (K:=ℝ) |>.mpr ((E n).bound (GG n) (s n))
  push_cast at hle
  exact hle

/-- A nonnegligible win would force either nonnegligible success of the
specific public word procedure, or a nonnegligible one-bit test. -/
theorem active_reduction (E : ∀ n, Attempt (level n)) (hs : Poly s) :
    ∃ (z : ∀ n, (E n).Advice (s n)) (U : ∀ n, Single (level n)),
      (∀ n, Focus (g n) (extra (level n))
        ((E n).localTest (GG n) (s n) (z n) ∘ rearrange (level n)) (U n)) ∧
      (∀ n, test (U n)) ∧
      (¬ Negligible (fun n => ((E n).win (GG n) (s n) : ℝ)) →
        ¬ Negligible (fun n => ((E n).word (GG n) (s n) : ℝ)) ∨
        ¬ Negligible (fun n => (advantage (g n) (U n) : ℝ))) := by
  obtain ⟨z,U,hf,ht,hb⟩ := choose_test g
    (fun n => (E n).localTest (GG n) (s n)) (fun n => (E n).error (GG n) (s n))
    (fun n => (E n).choose_slot (GG n) (s n))
  refine ⟨z,U,hf,ht,fun h => ?_⟩
  by_contra! hc
  apply h
  refine (hc.1.add (active hs (loss g hb hc.2))).of_le
    (fun n => Rat.cast_nonneg.mpr ((E n).nonneg (GG n) (s n))) ?_
  apply Eventually.of_forall
  intro n
  simpa only [Rat.cast_add] using (Rat.cast_le (K:=ℝ)).mpr ((E n).bound (GG n) (s n))

end
end SSEID.Protocol
