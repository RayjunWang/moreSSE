import Paper.StackLookup

/-! # Room for continuations and table bindings -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
open Binary (head tail push)
variable {i j k l d m r x y z w : ℕ} {s e t : List ℕ} {p q u : Term}
open Nat (pair)
variable {o : Op}
variable {H D D' M L : ℕ} {E : Env} {g : Cells}

def Low (M : ℕ) (s : List ℕ) := ∀ x ∈ s, x≤M

@[simp] theorem low_nil : Low M [] := by simp [Low]

@[simp] theorem low_cons : Low M (x::s) ↔ x≤M ∧ Low M s := by simp [Low]

theorem Low.cons (h : Low M s) (v : x≤M) : Low M (x::s) := low_cons.mpr ⟨v,h⟩

theorem mark_le (a : i≤19) (v : 400≤M) : mark i≤M := by
  have g := Nat.pair_lt_max_add_one_sq i 0
  have h : (max i 0+1)^2 ≤ (20:ℕ)^2 := Nat.pow_le_pow_left (by omega) _
  exact (g.le.trans h).trans v

theorem Low.mark (h : Low M s) (v : 400≤M) (a : i≤19) : Low M (mark i::s) :=
  h.cons (mark_le a v)

theorem number_le (o : Op) (v : 400≤M) : number o≤M := by
  apply le_trans _ v;cases o <;> decide

/-- The control and scope stacks together use at most H words at every
step, including when an earlier level of a table is recomputed. -/
inductive Walk (M H : ℕ) : Snap → Snap → Prop
  | idle {a : Snap} : Walk M H a a
  | one {z : Snap} {i : ℕ} {s e : List ℕ} {x : ℕ}
      (next : step M (picture (i::s) e x) = z)
      (control : Low M (i::s)) (env : Low M e) (value : x≤M)
      (room : (i::s).length+e.length ≤ H) :
      Walk M H (picture (i::s) e x) z
  | join {a b c : Snap} (u : Walk M H a b) (v : Walk M H b c) : Walk M H a c

def Performs (M D : ℕ) (e : List ℕ) (i x y : ℕ) :=
  ∀ s H, Low M s → Low M e → s.length+e.length+D ≤ H →
    Walk M H (picture (i::s) e x) (picture s e y)

theorem Performs.mono (v : Performs M D e i x y) (w : D≤D') : Performs M D' e i x y :=
  fun s H h a b => v s H h a (by omega)

end Bit

end WilliamsSSE.Paper.Machine
end
