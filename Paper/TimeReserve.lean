import Paper.TimeWork

/-! # Charging for moving, duplicating and deleting registers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

namespace Work

theorem flip (s : List (X → ℕ)) (a : Small n f) (b : Small n g) :
    Work n (f::g::s) (g::f::s) := by
  obtain ⟨k,v,h⟩ := widthBound (a.add b)
  refine ⟨exchange s.length,_,((Tiny.const 36).mul v).add (.const 23),fun x => ?_⟩
  have := h x
  exact Fast.exchange_heads (x:=f x) (y:=g x) (by omega) (by omega) (atX_length s x)

theorem dup (s : List (X → ℕ)) (a : Small n f) :
    Work n (f::(fun _ => 0)::s) (f::f::s) := by
  obtain ⟨k,v,h⟩ := widthBound a
  exact ⟨route 0 (s.length+2) (fun u => .seq (.push 0 u) (.push 1 u)),
   _,((Tiny.const 12).mul v).add (.const 7),fun x => Fast.duplicate (h x) (atX_length s x)⟩

theorem insert (h : Safe n s) : Work n s ((fun _ => 0)::s) := by
  induction s with
  | nil => exact ⟨.skip,_,Tiny.const 1,fun _ => .grow⟩
  | cons f s ih => exact ((ih h.tail).under _).thenDo (flip s h.head (.const _))

theorem free (h : Safe n s) : Work n ((fun _ => 0)::s) s := by
  induction s with
  | nil => exact ⟨.skip,_,Tiny.const 1,fun _ => .cut (s:=[])⟩
  | cons f s ih => exact (flip s (.const _) h.head).thenDo ((ih h.tail).under _)

theorem clear (s : List (X → ℕ)) (a : Small n f) : Work n (f::s) ((fun _ => 0)::s) := by
  obtain ⟨k,v,h⟩ := widthBound a
  exact ⟨Machine.Bit.clear,_,((Tiny.const 2).mul v).add (.const 1),fun x => Fast.clear_head (h x)⟩

theorem drop (h : Safe n s) (a : Small n f) : Work n (f::s) s :=
  (clear s a).thenDo (free h)

theorem copy (h : Safe n s) (e : Small n f) : Work n (f::s) (f::f::s) :=
  ((insert h).under f).thenDo (dup _ e)

theorem lift (v : Work n [f] [g]) (h : Safe n s) (a : Small n f) (b : Small n g) :
    Work n (f::s) (g::s) := by
  induction s with
  | nil => exact v
  | cons y s ih =>
    exact (flip _ a h.head).thenDo (((ih h.tail).under y).thenDo (flip _ h.head b))

end Work

end WilliamsSSE.Paper.Fast
end
