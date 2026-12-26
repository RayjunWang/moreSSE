import Paper.HeadTrace
import Paper.StackConfigurations

/-! # Counting configurations of the actual one-way-input machine -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open List
variable {Q : Type} {k n s t : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

/-- The head position on this input tape has N+1 possibilities, since it
can see the right endmarker and there is no left endmarker. -/
theorem Path.configurations [Fintype Q] (h : Path D s t (D.start w) q)
    (stop : D.step q = none) :
    t < Fintype.card Q * (w.length+1) * (s*4^s)^(k+1) := by
  obtain ⟨v,_,e,run,hv⟩ := h.frames (.start w s D)
  have a (i : Fin (t+1)) := hv i (Nat.le_of_lt_succ i.isLt)
  let g : Fin (t+1) → Record Q k w.length s := fun i => record (a i).1 (a i).2
  have gi : Function.Injective g := by
    intro i j f
    have u := record_injective (a i).1 (a j).1 (a i).2 (a j).2 f
    exact Fin.ext (no_repeat D.step v run (e.symm ▸ stop) i j
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) u)
  have z := Fintype.card_le_of_injective _ gi
  rw [Fintype.card_fin,records] at z
  exact z

theorem Path.exponential [Fintype Q] (h : Path D s t (D.start w) q)
    (stop : D.step q = none) :
    t < 2 ^ (Fintype.card Q + w.length + 2 + (k+1)*(s+4*s)) := by
  refine lt_of_lt_of_le (h.configurations stop) ?_
  apply le_trans _ (config_limit (Fintype.card Q) w.length (k+1) s 4)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
