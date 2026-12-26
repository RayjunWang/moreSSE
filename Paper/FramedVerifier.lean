import Paper.FramedFields

/-!
# Only a correctly framed message passing the sum test receives a challenge
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p)

def screen (s : Bits) : Option (Message p) :=
  (parse (first p) s).bind fun m => if sumOk p m then some m else none

theorem screened (s : Bits) (m : Message p) :
    screen p s = some m ↔ s = write (first p) m ∧ sumOk p m := by
  rw [screen,← parsed]
  cases e : parse (first p) s with
  | none => simp
  | some z =>
    by_cases h : sumOk p z
    · simp [h]
      exact fun eq => eq ▸ h
    · simp [h]
      rintro rfl
      exact h

def packet (D : VerifierString p) (s e a : Bits) : Prop :=
  ∃ m, screen p s = some m ∧ ∃ i, parse challenge e = some i ∧
  ∃ t, parse (reply p) a = some t ∧ checks p P G D m (position i) t

theorem packet_iff (D : VerifierString p) (m : Message p) (i : Fin 4) (a : Reply p) :
    packet p P G D (write (first p) m) (write challenge i) (write (reply p) a) ↔
      checks p P G D m (position i) a := by
  constructor
  · rintro ⟨z,s,j,t,b,r,w⟩
    have e := ((screened _ _ _).mp s).1
    have eq := congrArg (parse (first p)) e
    rw [round_trip,round_trip] at eq
    rw [round_trip] at t r
    rwa [Option.some.inj eq,Option.some.inj t,Option.some.inj r]
  intro h
  exact ⟨m,(screened _ _ _).mpr ⟨rfl,h.1⟩,i,round_trip _ _,a,round_trip _ _,h⟩

end SSEID.Protocol.Wire.Framed
end
