import Paper.FramedClock

/-!
# Exactly one new session per block of rounds
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {A : Type} {p : Params} (V : Peer p A)
variable (P : Public p) (G : Generator p) (x : Share p)
theorem clock (n : ℕ) (t : Fin n → Coins p) (m : Memory p A) :
    (run V P G x n t m).2.1.val = (m.2.1.val+n)%p.rounds := by
  induction n generalizing m with
  | zero => exact (Nat.mod_eq_of_lt m.2.1.isLt).symm
  | succ n ih =>
    rw [run,ih]
    obtain ⟨a,d,e⟩ := slot_eq V P G x m (t 0)
    rw [e,slot_index,Nat.mod_add_mod]
    congr 1
    omega

theorem run_clear (n : ℕ) (t : Fin n → Coins p) (m : Memory p A) (h : clearAtZero m) :
    clearAtZero (run V P G x n t m) := by
  induction n generalizing m with
  | zero => exact h
  | succ n ih => exact ih _ _ (tick_clear _ _ _ _ _ _)

theorem boundary (s : ℕ) (t : Fin (s*p.rounds) → Coins p) (a : A) :
    ∃ b, run V P G x (s*p.rounds) t (restart p a) = restart p b := by
  have r := run_clear V P G x _ t (restart p a) (fun _ => rfl)
  have e : (run V P G x _ t (restart p a)).2.1.val = 0 := by
    rw [clock]
    change (0 + s*p.rounds)%p.rounds = _
    rw [zero_add,Nat.mul_mod_left]
  exact ⟨_,Prod.ext rfl (Prod.ext (Fin.ext e) (r e))⟩

end SSEID.Protocol.Wire.Framed
end
