import Paper.ExplicitTable

/-! # The finite input test and transition table -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

inductive State (R : Type) (T : ℕ)
  | scan (c : Index T)
  | read (c : Index T)
  | take (c : Index T)
  | look (c : Index T)
  | undo (c : Index T)
  | stop
  | machine (r : R)
  deriving Fintype

def liftGate : Gate R k → Gate (State R T) k
  | .halt => .halt
  | .go q => .go (.machine q)
  | .push i b q => .push i b (.machine q)
  | .pop i q => .pop i (.machine q)
  | .branch i e q r => .branch i e (.machine q) (.machine r)

/-- T is the prefix length. The simulation budget a is used to build the finite
gate table. During a run all transitions are binary stack gates. -/
def device (M : Device R k) (T a : ℕ) : Device (State R T) k where
  entry := .scan (idx T 1)
  gate
    | .scan c =>
      if c.val < 2^T then .branch 0 .nonempty (.read c) (.look c)
      else .go (.undo c)
    | .read c =>
      .branch 0 .odd (.take (idx T (top true c.val))) (.take (idx T (top false c.val)))
    | .take c => .pop 0 (.scan c)
    | .look c => if table M a c then .go .stop else .push 0 true .stop
    | .undo c =>
      if c.val ≤ 1 then .go (.machine M.entry)
      else .push 0 (oddBit c.val) (.undo (idx T (c.val/2)))
    | .stop => .halt
    | .machine q => liftGate (M.gate q)

def lifted (T : ℕ) (u : Point R k) : Point (State R T) k := (.machine u.1,u.2)

theorem machine_step :
    (device M T a).step (lifted T u) = (M.step u).map (lifted T) := by
  change (liftGate (M.gate u.1)).step u.2 = ((M.gate u.1).step u.2).map _
  cases M.gate u.1 <;> simp only [liftGate,Gate.step,Option.map, lifted]
  split <;> rfl

theorem machine_track (p : Track M m t u v) :
    Track (device M T a) m t (lifted T u) (lifted T v) := by
  induction p with
  | nil h => exact .nil h
  | cons h e _ ih => exact .cons h (by rw [machine_step,e];rfl) ih

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
