import Paper.ClippedSupport
import Mathlib.Computability.Primrec.List

/-!
# Primitive recursion for the arithmetic and iteration instructions
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem raise_prim : Primrec₂ (fun x y : ℕ => x ^ y) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem Op.primitive (o : Op) : Primrec₂ o.apply := by
  cases o with
  | add => exact nat_add
  | sub => exact nat_sub
  | mul => exact nat_mul
  | div => exact nat_div
  | mod => exact nat_mod
  | pow => exact raise_prim
  | pair => exact Primrec₂.natPair
  | left => exact fst.comp (unpair.comp fst)
  | right => exact snd.comp (unpair.comp fst)

theorem byIteration {g : α → ℕ → β} {d : α → ℕ} (hd : Primrec d)
    (init : Primrec fun x => g x 0) {step : α → ℕ × β → β} (pr : Primrec₂ step)
    (recEq : ∀ x l, g x (l+1) = step x (l, g x l)) :
    Primrec fun x => g x (d x) := by
  apply (nat_rec' hd init pr).of_eq
  intro x
  generalize d x = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recEq]
    exact congrArg (fun y => step x (k,y)) ih

end WilliamsSSE.Paper.Machine
end
