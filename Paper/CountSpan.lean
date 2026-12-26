import Paper.CountSwitches

/-! # Membership is determined on the missing periods after the sign correction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset WilliamsSSE.Periods Matrix
variable {m N : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} {x : SG.Vector N} {i : Fin N}

def Explains (A : Matrix (Fin m) (Fin m) ℕ) (x : SG.Vector N) (t : Fin N → Fin 2) :=
  ∀ i : Fin N, count (i.val+1) A = 0 → x i = toggles A t i

theorem sign_certificate (h : x ∈ SG.group A N) : ∃ t, Explains A x t := by
  change x ∈ AddSubgroup.closure {v | ∃ i : Fin N, (SG.plan N).allowed A (i.val+1) v} at h
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0,fun _ _ => by rw [toggles_zero]⟩
  | add a b _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    exact ⟨s+t,fun i e => by rw [Pi.add_apply,hs i e,ht i e,toggles_add,Pi.add_apply]⟩
  | neg a _ ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨-s,fun i e => by rw [Pi.neg_apply,hs i e,toggles_neg,Pi.neg_apply]⟩
  | mem a h =>
    obtain ⟨i,(⟨u,d,rfl⟩|⟨u,rfl⟩)⟩ := h
    · refine ⟨0,fun j e => ?_⟩
      change SG.rotation N (i.val+1) d j = _
      have z : i.val+1 ≠ j.val+1 := by
        intro f
        have q : i = j := Fin.ext (Nat.succ.inj f)
        subst j
        exact u.ne' e
      rw [toggles_zero]
      exact Fin.ext (by rw [rotation_val,if_neg z];rfl)
    · refine ⟨Pi.single i 1,fun j _ => ?_⟩
      rw [toggles_one,toggleEntry,if_pos u]
      rfl

theorem group_test (A : Matrix (Fin m) (Fin m) ℕ) (x : SG.Vector N) :
    x ∈ SG.group A N ↔ ∃ t, Explains A x t := by
  refine ⟨sign_certificate,?_⟩
  rintro ⟨t,h⟩
  have w : x - toggles A t ∈ SG.group A N := by
    rw [← SG.resolve (x-toggles A t)]
    apply AddSubgroup.sum_mem
    intro i _
    by_cases b : count (i.val+1) A=0
    · rw [Pi.sub_apply,h _ b,sub_self,map_zero]
      exact AddSubgroup.zero_mem _
    exact SG.phase_mem _ i (Nat.pos_of_ne_zero b) _
  simpa using (SG.group A N).add_mem w (toggles_mem A t)

end WilliamsSSE.Paper.Machine
end
