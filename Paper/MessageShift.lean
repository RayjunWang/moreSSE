import Paper.MessageRegisters

/-!
# The slot register advances by a cyclic shift
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed

variable {A : Type} {p : Params}

theorem advance_index (i : Fin p.rounds) (a : A) (d : Option (VerifierString p)) :
    (advanceSlot p i a d).2.1.val = (i.val + 1) % p.rounds := by
  unfold advanceSlot
  split
  · next h => exact (Nat.mod_eq_of_lt h).symm
  · next h =>
    have e : i.val + 1 = p.rounds := by omega
    change 0 = (i.val + 1) % p.rounds
    rw [e,Nat.mod_self]

theorem slot_bit (i j : Fin p.rounds) (a : A) (d : Option (VerifierString p)) :
    (advanceSlot p i a d).2.1 = j ↔ i.val = (j.val+p.rounds-1) % p.rounds := by
  rw [Fin.ext_iff,advance_index]
  have hi := i.isLt
  have hj := j.isLt
  by_cases e : j.val = 0
  · rw [e,zero_add,Nat.mod_eq_of_lt (show p.rounds-1 < p.rounds by omega)]
    by_cases h : i.val+1 < p.rounds
    · rw [Nat.mod_eq_of_lt h]
      omega
    rw [show i.val+1 = p.rounds by omega,Nat.mod_self]
    omega
  rw [show j.val+p.rounds-1 = j.val-1+p.rounds by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (show j.val-1 < p.rounds by omega)]
  by_cases h : i.val+1 < p.rounds
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [show i.val+1 = p.rounds by omega,Nat.mod_self]
  omega

end SSEID.Circuit.Messages
end
