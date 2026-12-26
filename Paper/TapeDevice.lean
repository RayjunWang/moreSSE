import Paper.TapeTuple

/-! # Finite control and binary stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}

/-- Stack tops are at the least significant end. The empty stack is 0.
Pushing a zero onto an empty stack leaves it empty. The tests observe
emptiness, the low bit, or the presence of a second bit. -/
abbrev Bank (k : ℕ) := Fin (k+1) → ℕ
abbrev Point (Q : Type) (k : ℕ) := Q × Bank k

inductive Gate (Q : Type) (k : ℕ)
  | halt
  | go (q : Q)
  | push (i : Fin (k+1)) (u : Bool) (q : Q)
  | pop (i : Fin (k+1)) (q : Q)
  | branch (i : Fin (k+1)) (e : Peek) (q r : Q)

def Gate.step : Gate Q k → Bank k → Option (Point Q k)
  | .halt, _ => none
  | .go q, s => some (q,s)
  | .push i u q, s => some (q,Function.update s i (top u (s i)))
  | .pop i q, s => some (q,Function.update s i (s i/2))
  | .branch i e q r, s => some (if e.eval (s i) then q else r,s)

structure Device (Q : Type) (k : ℕ) where
  entry : Q
  gate : Q → Gate Q k

def bank (k : ℕ) (s : List ℕ) : Bank k := fun i => get s i.val

def Device.start (M : Device Q k) (x : ℕ) : Point Q k := (M.entry,bank k [x])

def Device.step (M : Device Q k) (a : Point Q k) := (M.gate a.1).step a.2

def Within (m : ℕ) (a : Point Q k) := ∀ i, a.2 i≤m

/-- Exactly d single steps, staying within the given cap throughout. -/
inductive Track (M : Device Q k) (m : ℕ) : ℕ → Point Q k → Point Q k → Prop
  | nil {a : Point Q k} (h : Within m a) : Track M m 0 a a
  | cons {a b c : Point Q k} {t} (h : Within m a) (e : M.step a=some b) (r : Track M m t b c) :
      Track M m (t+1) a c

def Reaches (M : Device Q k) (m : ℕ) (a b : Point Q k) :=
  ∃ d, Track M m d a b

end Bit

end WilliamsSSE.Paper.Machine
end
