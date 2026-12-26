import Paper.TapeBoundary

/-! # Pairing and projection of natural numbers on the binary stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Easy

theorem pair (p : Easy n s f) (q : Easy n s g) : Easy n s fun x => Nat.pair (f x) (g x) :=
  p.inc.le q ((q.mul q).add p) (((p.mul p).add p).add q)

theorem left (p : Easy n s f) : Easy n s fun x => (f x).unpair.1 := by
  have q := p.sqrt
  have t := p.sub (q.mul q)
  apply (t.inc.le q t q).congr
  intro x
  dsimp [Nat.unpair]
  split <;> split <;> omega

theorem right (p : Easy n s f) : Easy n s fun x => (f x).unpair.2 := by
  have q := p.sqrt
  have t := p.sub (q.mul q)
  apply (t.inc.le q q (t.sub q)).congr
  intro x
  dsimp [Nat.unpair]
  split <;> split <;> omega

end Easy

end Bit

end WilliamsSSE.Paper.Machine
end
