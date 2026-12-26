import Paper.ListingIndex

/-! # Decoding the exchange cost by a bounded test on each coordinate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

def Hot (d j : ℕ) := ∃ l < j, d * 2^(l+1) = j

theorem hot_gt (p : 0 < d) (h : Hot d j) : d < j := by
  obtain ⟨l,_,rfl⟩ := h
  simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (show l+1 ≠ 0 by omega)) p

theorem hot_iff (p : 0 < d) : Hot d j ↔ d+d = j ∨ Hot (d+d) j := by
  constructor
  · rintro ⟨_|l,b,t⟩
    · left;simpa [two_mul,mul_two] using t
    right
    exact ⟨l,by omega,by rw [← mul_two,mul_assoc,← pow_succ'];exact t⟩
  rintro (rfl|⟨l,b,rfl⟩)
  · exact ⟨0,by omega,by simp [mul_two]⟩
  have v : l+1 < 2^(l+1) := Nat.lt_two_pow_self
  exact ⟨l+1,v.trans_le (Nat.le_mul_of_pos_left _ (by omega)),by rw [← mul_two,mul_assoc,← pow_succ']⟩

theorem turn_val [NeZero d] (a : Fin d) (j : Fin N) :
    (SG.rotation N d a j).val = if d = j.val+1 then a.val else 0 := by
  by_cases e : d = j.val+1
  · subst d
    simp [SG.rotation,SG.transfer]
  simp [SG.rotation,e]

open scoped Classical in
theorem sign_val (d : ℕ) [NeZero d] (j : Fin N) :
    (SG.sign N d j).val = if Hot d (j.val+1) then (j.val+1)/2 else 0 := by
  have p := NeZero.pos d
  by_cases t : d ≤ N
  · rw [SG.link,Pi.add_apply,Fin.val_add,turn_val,
      sign_val (d+d) j,hot_iff p]
    by_cases e : d+d = j.val+1
    · have f : ¬ Hot (d+d) (j.val+1) := fun h => (hot_gt (by omega) h).ne e
      rw [if_neg f]
      simp [e,Orbits.half,Nat.mod_eq_of_lt (show (j.val+1)/2 < j.val+1 by omega)]
    by_cases h : Hot (d+d) (j.val+1)
    · simp [e,h,Nat.mod_eq_of_lt (show (j.val+1)/2 < j.val+1 by omega)]
    simp [e,h]
  have f : ¬ Hot d (j.val+1) := fun h => by have := hot_gt p h;omega
  rw [SG.beyond _ _ (by omega)]
  simp [f]
termination_by N+1-d
decreasing_by omega

end WilliamsSSE.Paper.Listing
end
