import Paper.FramedLearning

/-!
# Slots, aborts and resets of the header
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
theorem slot_eq (m : Memory p A) (c : Coins p) :
    ∃ a d, tick V P G x m c = advanceSlot p m.2.1 a d := by
  rw [tick_eq]
  simp only [plan]
  cases available V m with
  | none => exact ⟨_,_,rfl⟩
  | some D => exact ⟨_,_,rfl⟩

theorem slot_index (i : Fin p.rounds) (a : A) (d : Option (VerifierString p)) :
    (advanceSlot p i a d).2.1.val = (i.val+1)%p.rounds := by
  unfold advanceSlot
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  next h =>
    have z : i.val+1 = p.rounds := by omega
    rw [z,Nat.mod_self]
    rfl

def clearAtZero (m : Memory p A) : Prop := m.2.1.val = 0 → m.2.2 = none

theorem tick_clear (m : Memory p A) (c : Coins p) : clearAtZero (tick V P G x m c) := by
  obtain ⟨a,d,e⟩ := slot_eq V P G x m c
  rw [e]
  unfold advanceSlot
  split
  · exact fun h => False.elim (Nat.succ_ne_zero _ h)
  exact fun _ => rfl

theorem silent (m : Memory p A) (c : Coins p) (h : m.2.1.val ≠ 0) (k : m.2.2 = none) :
    tick V P G x m c = advanceSlot p m.2.1 m.1 none := by
  simp [tick_eq,plan,available,idle,h,k]

end SSEID.Protocol.Wire.Framed
end
