import Paper.FramedVerifier

/-!
# Early rejection in the interactive experiment
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p)

variable {A : Type} (D : VerifierString p) (C : Prover p A)

def early (a : A) (e : Fin 4) : Option (Reply p × A) :=
  match C.send a with
  | none => none
  | some m =>
    if sumOk p m then
      match C.answer a e with
      | none => none
      | some t => if checks p P G D m (position e) t.1 then some t else none
    else none

theorem early_eq (a : A) (e : Fin 4) :
    early p P G D C a e = C.accepted P G D a e := by
  unfold early Prover.accepted
  cases C.send a with
  | none => rfl
  | some m =>
    cases C.answer a e with
    | none => simp
    | some t =>
      by_cases h : sumOk p m
      · simp only [if_pos h]
      have z : ¬checks p P G D m (position e) t.1 := fun k => h k.1
      simp only [if_neg h,if_neg z]

theorem next_equation (a : A) (k : ℕ) :
    C.accept P G D (k+1) a =
      avg (fun e => match early p P G D C a e with
        | some t => C.accept P G D k t.2
        | none => 0) := by
  rw [Prover.accept]
  apply avg_congr
  intro e
  rw [early_eq]
  rfl

end SSEID.Protocol.Wire.Framed
end
