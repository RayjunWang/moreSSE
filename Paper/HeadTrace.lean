import Paper.HeadRecord

/-! # The bounded run determines its sequence of configurations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open List
variable {Q : Type} {k n s t : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

theorem Path.frames (h : Path D s t p q) (a : Region w s p) :
    ∃ f : ℕ → Frame Q k, f 0 = p ∧ f t = q ∧
      (∀ i < t, D.step (f i) = some (f (i+1))) ∧
      ∀ i ≤ t, Region w s (f i) ∧ Inside s (f i).work := by
  induction h with
  | @nil p d =>
    exact ⟨fun _ => p,rfl,rfl,fun i hi => by omega,fun _ _ => ⟨a,d⟩⟩
  | @cons p q r t d e _ ih =>
    obtain ⟨g,g₀,g₁,g₂,g₃⟩ := ih (a.advance d e)
    let f : ℕ → Frame Q k := fun i => Nat.casesOn i p g
    refine ⟨f,rfl,g₁,?_,?_⟩
    · rintro (_|i) hi
      · exact e.trans (congrArg some g₀.symm)
      exact g₂ i (Nat.lt_of_succ_lt_succ hi)
    rintro (_|i) hi
    · exact ⟨a,d⟩
    exact g₃ i (Nat.le_of_succ_le_succ hi)

theorem Path.endpoint (h : Path D s t (D.start w) q) :
    Region w s q ∧ Inside s q.work := by
  obtain ⟨f,_,e,_,g⟩ := h.frames (.start w s D)
  rw [← e]
  exact g t le_rfl

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
