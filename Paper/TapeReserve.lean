import Paper.TapeWork

/-! # Inserting and freeing a temporary stack -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Work

theorem flip (s : List (X → ℕ)) (a : Small n f) (b : Small n g) :
    Work n (f::g::s) (g::f::s) := by
  refine ⟨exchange s.length,_,((Small.const 4).mul (a.add b)).add (.const 2),fun x => ?_⟩
  exact Exec.exchange_heads (x:=f x) (y:=g x) (by omega) (by omega) (atX_length s x)

theorem dup (s : List (X → ℕ)) (a : Small n f) :
    Work n (f::(fun _ => 0)::s) (f::f::s) :=
  ⟨route 0 (s.length+2) (fun u => .seq (.push 0 u) (.push 1 u)),
   _,((Small.const 4).mul a).add (.const 2),fun x => Exec.duplicate le_rfl (atX_length s x)⟩

theorem insert (h : Safe n s) : Work n s ((fun _ => 0)::s) := by
  induction s with
  | nil => exact ⟨.skip,_,Small.const 0,fun _ => .grow⟩
  | cons f s ih => exact ((ih h.tail).under _).thenDo (flip s h.head (.const _))

theorem free (h : Safe n s) : Work n ((fun _ => 0)::s) s := by
  induction s with
  | nil => exact ⟨.skip,_,Small.const 0,fun _ => .cut (s:=[])⟩
  | cons f s ih => exact (flip s (.const _) h.head).thenDo ((ih h.tail).under _)

theorem clear (s : List (X → ℕ)) (f : X → ℕ) : Work n (f::s) ((fun _ => 0)::s) :=
  ⟨Bit.clear,_,Small.const 0,fun x => Exec.clear_head (f x)⟩

theorem drop (h : Safe n s) (f : X → ℕ) : Work n (f::s) s :=
  (clear s f).thenDo (free h)

theorem copy (h : Safe n s) (e : Small n f) : Work n (f::s) (f::f::s) :=
  ((insert h).under f).thenDo (dup _ e)

end Work

end Bit

end WilliamsSSE.Paper.Machine
end
