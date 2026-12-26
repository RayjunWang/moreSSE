import Paper.FramedTraffic

/-!
# Uniqueness of a single round on a fixed tape
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

theorem write_injective {n : ℕ} {A : Type} (code : A ≃ Vec n) :
    Function.Injective (write code) := by
  intro a b h
  have e := congrArg (parse code) h
  rwa [round_trip,round_trip,Option.some.injEq] at e

variable (D : VerifierString p) (i : Fin p.rounds) (c : Coins p) (e : Fin 4)

def RunsRound (q : Packet p) : Prop :=
  q.2.1 = e ∧ ∃ a,
    step p P G x (.ready D i.val) (.emit c) =
      (.pending D i.val a,some (write (first p) q.1)) ∧
    step p P G x (.pending D i.val a) (.ask i.val (write challenge e)) =
      (after p D i.val,some (write (reply p) q.2.2))

theorem round_iff (q : Packet p) :
    RunsRound p P G x D i c e q ↔
    q = ((honest p P G D x (position e) c).1,e,
      (honest p P G D x (position e) c).2) := by
  constructor
  · rintro ⟨h,a,u,v⟩
    rw [sends] at u
    obtain ⟨u₁,u₂⟩ := Prod.mk.inj u
    have h₁ : openings p x c = a := (State.pending.inj u₁).2.2
    subst a
    rw [replies] at v
    exact Prod.ext (write_injective _ (Option.some.inj u₂).symm)
      (Prod.ext h (write_injective _ (Option.some.inj (Prod.mk.inj v).2).symm))
  rintro rfl
  exact ⟨rfl,openings p x c,sends p P G x D i c,replies p P G x D i.val _ e⟩

end SSEID.Protocol.Wire.Framed
end
