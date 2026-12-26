import Paper.TimeResult

/-! # Reading and shifting one binary digit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem Work.halve (n f : X → ℕ) (s : List (X → ℕ)) :
    Work n (f::s) ((fun x => f x/2)::s) :=
  ⟨.pop 0,_,Tiny.const 1,fun _ => .pop (a:=[])⟩

theorem Work.twice (n f : X → ℕ) (s : List (X → ℕ)) :
    Work n (f::s) ((fun x => 2*f x)::s) :=
  ⟨.push 0 false,_,Tiny.const 1,fun _ => .push (b:=false) (a:=[])⟩

theorem Tick.low (x : ℕ) (w : List ℕ) :
    Tick 2 (.branch 1 .odd (.push 0 true) .skip) (0::x::w) (x%2::x::w) := by
  by_cases h : x%2=1
  · rw [h]
    exact .yes (by simp [Peek.eval,Machine.Bit.get,h]) (.push (a:=[]) (x:=0) (b:=true))
  rw [show x%2=0 by omega]
  exact .no (by simp [Peek.eval,Machine.Bit.get,h]) .skip

namespace Quick

theorem half (v : Quick n s f) : Quick n s fun x => f x/2 :=
  ⟨v.bound.mono (fun _ => Nat.div_le_self ..),fun h => (v.run h).thenDo (.halve ..)⟩

theorem twice (v : Quick n s f) : Quick n s fun x => 2*f x :=
  ⟨(Small.const _).mul v.bound,fun h => (v.run h).thenDo (.twice ..)⟩

theorem low (v : Quick n s f) : Quick n s fun x => f x%2 := by
  refine v.letIn ⟨v.bound.mono (fun _ => Nat.mod_le ..),fun h => ?_⟩
  exact (Work.insert h).thenDo ⟨.branch 1 .odd (.push 0 true) .skip,_,Tiny.const 2,
    fun x => Tick.low (f x) (atX s x)⟩

end Quick

end WilliamsSSE.Paper.Fast
end
