import Paper.FramedPacket
import Paper.FramedReview

/-!
# Characterization of the complete honest exchange
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

variable (D : VerifierString p) (c : Fin p.rounds → Coins p) (e : Fin p.rounds → Fin 4)

def Executes (t : Transcript p) : Prop :=
  step p P G x .initial (.start (write (beginCode p) t.1)) = (.ready D 0,none) ∧
  ∀ i, RunsRound p P G x D i (c i) (e i) (t.2 i)

theorem executes_iff (t : Transcript p) :
    Executes p P G x D c e t ↔ transcript p t = exchange p P G D x c e := by
  unfold exchange
  rw [Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨h,v⟩
    rw [starts] at h
    exact Prod.ext (State.ready.inj (Prod.mk.inj h).1).1
      (funext fun i => (round_iff p P G x D i (c i) (e i) _).mp (v i))
  rintro rfl
  exact ⟨starts p P G x D,fun i => (round_iff p P G x D i (c i) (e i) _).mpr rfl⟩

theorem accept_run (z : Factors p.d p.h) (hz : statement p P z) (t : Transcript p)
    (h : Executes p P G (encode p z hz.2.1) D c e t) :
    review p P G (frames p t) := by
  have w := verifies_exchange p P G D z hz c e
  rw [← (executes_iff _ _ _ _ _ _ _ _).mp h] at w
  simpa using (review_iff _ _ _ _).mpr w

end SSEID.Protocol.Wire.Framed
end
