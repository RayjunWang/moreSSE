import Paper.TimeCancel

/-! # All sign columns vanish after one pass through the periods -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry toggles)
open WilliamsSSE.Periods Finset
namespace Sweep
variable {N m k : ℕ} {E : Mat m m} {x y u : SG.Vector N} {i : Fin N}
variable {C : Field N}

def update (C : Field N) (i : Fin N) := sweep C i (selected C i)

def eliminated (C : Field N) (k : ℕ) := ∀ j i : Fin N, i.val < k → C j.castSucc i = 0

theorem update_elim (p : binary C) (q : eliminated C i.val) :
    eliminated (update C i) (i.val+1) := by
  intro j k e
  unfold update sweep cancelAt
  by_cases t : k=i
  · subst k
    split
    next a => exact a
    next a =>
      rw [Pi.sub_apply,half_same (p j) (selected_binary p i) a (active a),sub_self]
  have u : k.val < i.val := by have : k.val≠i.val := fun z => t (Fin.ext z);omega
  have h : selected C i k = 0 := by
    unfold selected
    cases firstCol C i with
    | none => rfl
    | some j => exact q j k u
  split
  · exact q j k u
  · rw [Pi.sub_apply,q j k u,h,sub_zero]

def run (C : Field N) : ℕ → Field N
  | 0 => C
  | k+1 => if e : k<N then update (run C k) ⟨k,e⟩ else run C k

theorem run_ok (p : binary C) (e : k ≤ N) :
    binary (run C k) ∧ eliminated (run C k) k ∧ (feasible C ↔ feasible (run C k)) := by
  induction k with
  | zero => exact ⟨p,fun _ _ t => (Nat.not_lt_zero _ t).elim,Iff.rfl⟩
  | succ k ih =>
    obtain ⟨b,d,r⟩ := ih (by omega)
    rw [run.eq_2,dif_pos (show k<N from e)]
    have q := selected_binary b ⟨k,e⟩
    exact ⟨fun j => cancel_binary q (b j),update_elim b d,
      r.trans (preserve b q (selected_mem _ _) _)⟩

theorem final_test (p : binary C) :
    feasible C ↔ run C N (Fin.last N) = 0 := by
  obtain ⟨_,d,r⟩ := run_ok p le_rfl
  have z : span (run C N) = ⊥ := by
    apply bot_unique
    apply (AddSubgroup.closure_le _).mpr
    rintro w ⟨j,rfl⟩
    exact AddSubgroup.mem_bot.mpr (funext fun i => d j i i.isLt)
  rw [r,feasible,z,AddSubgroup.mem_bot]

end Sweep

end WilliamsSSE.Paper.Fast
end
