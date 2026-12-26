import Paper.FramedClaimant
import Paper.Identification

/-!
# Exact acceptance probability and the extraction guarantee
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable {p : Params} {A : Type} (C : Claimant p A)
variable (P : Public p) (G : Generator p) (D : VerifierString p)
def proceed : ℕ → A → ℚ
  | 0,_ => 1
  | j+1,a => avg fun e => match checkStep C P G D a e with
    | none => 0
    | some b => proceed j b

def fresh (a : A) : ℚ :=
  avg fun d => proceed C P G d p.rounds (C.start (write (beginCode p) d) a)

theorem proceed_eq (j : ℕ) (a : A) :
    proceed C P G D j a = (typed C).accept P G D j a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [proceed,Prover.accept]
    apply avg_congr
    intro e
    rw [check_eq,Prover.branch]
    cases (typed C).accepted P G D a e with
    | none => rfl
    | some t => exact ih _

theorem fresh_eq (a : A) : fresh C P G a = (typed C).session P G p.rounds a :=
  avg_congr fun d => proceed_eq C P G d _ _

open SSEID.Circuit Rates

theorem additive {H : ∀ n, Generator (level n)} (h : Identification H) (n : ℕ)
    (U : Claimant (level n) A) (Y : Public (level n)) (f : format (level n) Y) (a : A) :
    fresh U Y (H n) a <
      (typed U).sessionWord Y (H n) (level n).rounds a + (1/2:ℚ)^(level n).lam := by
  rw [fresh_eq]
  exact lt_of_le_of_lt (h.extract n A (typed U) Y f a) (add_lt_add_right (h.error n) _)

end SSEID.Protocol.Wire.Framed
end
