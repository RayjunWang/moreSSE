import Paper.TapeTime

/-! # The finite set of control locations of a program -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {p q : Cmd} {l r : List Cmd} {s t w : List ℕ}

def width : Cmd → ℕ
  | .skip => 0
  | .push i _ | .pop i => i
  | .seq p q => max (width p) (width q)
  | .loop i _ p => max i (width p)
  | .branch i _ p q => max i (max (width p) (width q))

def labels : Cmd → List Cmd → Finset (List Cmd)
  | .seq p q, l => insert (.seq p q::l) (labels p (q::l) ∪ labels q l)
  | .branch i e p q, l =>
    insert (.branch i e p q::l) (labels p l ∪ labels q l)
  | .loop i e p, l => insert (.loop i e p::l) (labels p (.loop i e p::l))
  | c,l => {c::l}

theorem label_head (p : Cmd) (l : List Cmd) : p::l ∈ labels p l := by
  cases p <;> simp [labels]

abbrev Locations (p : Cmd) := insert ([] : List Cmd) (labels p [])

def pc (p : Cmd) (l : List Cmd) : ↥(Locations p) :=
  if h : l∈Locations p then ⟨l,h⟩ else ⟨[],Finset.mem_insert_self ..⟩

theorem pc_val (h : l∈Locations p) : (pc p l).val=l := by simp [pc,h]

def index (p : Cmd) (i : ℕ) : Fin (width p+1) :=
  ⟨min i (width p),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem index_val (h : i≤width p) : (index p i).val=i := min_eq_left h

def dispatch (p : Cmd) : List Cmd → Gate ↥(Locations p) (width p)
  | [] => .halt
  | .skip::l => .go (pc p l)
  | .push i u::l => .push (index p i) u (pc p l)
  | .pop i::l => .pop (index p i) (pc p l)
  | .seq a b::l => .go (pc p (a::b::l))
  | .branch i e a b::l => .branch (index p i) e (pc p (a::l)) (pc p (b::l))
  | .loop i e a::l =>
    .branch (index p i) e (pc p (a::.loop i e a::l)) (pc p l)

def compile (p : Cmd) : Device ↥(Locations p) (width p) :=
  ⟨pc p [p], fun i => dispatch p i.val⟩

def pos (p : Cmd) (l : List Cmd) (s : List ℕ) : Point ↥(Locations p) (width p) :=
  (pc p l, bank (width p) s)

end Bit

end WilliamsSSE.Paper.Machine
end
