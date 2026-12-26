import Paper.ExplicitReadSize

/-! # One-sided work tapes over a four-symbol alphabet -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

inductive Symbol
  | blank
  | bottom
  | digit (b : Bool)
  deriving Fintype, DecidableEq

inductive Motion
  | left | stay | right
  deriving DecidableEq

instance : Fintype Motion := ⟨{.left,.stay,.right},by intro d;cases d <;> simp⟩

structure Tape where
  pos : ℕ
  cells : ℕ → Symbol

def Tape.read (v : Tape) := v.cells v.pos

def origin : Tape := ⟨0,fun _ => .blank⟩

def Tape.step (v : Tape) (b : Symbol) (d : Motion) : Tape where
  pos := match d with
    | .left => v.pos-1
    | .stay => v.pos
    | .right => v.pos+1
  cells := Function.update v.cells v.pos b

def addCell (v : Tape) (b : Symbol) : Tape :=
  ⟨v.pos+1,Function.update v.cells (v.pos+1) b⟩

theorem Tape.right (v : Tape) : v.step v.read .right = ⟨v.pos+1,v.cells⟩ := by
  simp [Tape.step,Tape.read]

theorem add_read (v : Tape) (b : Symbol) : (addCell v b).read = b := by
  simp [addCell,Tape.read]

theorem write_after (v : Tape) (b : Symbol) :
    (v.step v.read .right).step b .stay = addCell v b := by
  rw [v.right]; rfl

def Clear (v : Tape) : Prop := ∀ j > v.pos, v.cells j = .blank

theorem Clear.install {v : Tape} (p : Clear v) (b : Symbol) : Clear (addCell v b) := by
  intro j h
  change v.pos+1 < j at h
  simp only [addCell,Function.update_of_ne h.ne',p j (by omega)]

theorem Clear.erase {v : Tape} (p : Clear v) (b : Symbol) :
    (addCell v b).step .blank .left = v := by
  have h : v.cells (v.pos+1) = .blank := p _ (Nat.lt_succ_self _)
  simp [addCell,Tape.step,← h]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
