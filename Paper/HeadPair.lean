import Paper.HeadControl

/-! # Two local transitions per simulated instruction -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

variable {q r : Option R} {l : List Bool} {read : Bool} {p : Plan k} {w z' : Bank k}

theorem two (a : Inside n (stored w)) (b : Inside n (stored z'))
    (e : (compile M).transition (.ready q) l.head? (view (stored w)) =
      some (issue r read p)) (h : Works n p w z') :
    Path (compile M) n 2 (frame q l w) (frame r (if read then l.tail else l) z') := by
  let mid : Frame (Control R k) k :=
    ⟨.finish r p.2,if read then l.tail else l,change (stored w) p.1⟩
  refine .cons (q:=mid) a ?_ (.cons h.inside ?_ (.nil b))
  · simp only [Program.step,frame,e,Option.map_some]
    rfl
  simp only [Program.step,mid,compile,Option.map_some,Frame.execute,Bool.false_eq_true,
    ↓reduceIte,h.returns]
  rfl

theorem action_correct {g : Gate R k} {y : R} (e : g.step w = some (y,z'))
    (b : Inside n (stored z')) :
    ∃ p, action g (view (stored w)) = issue (some y) false p ∧ Works n p w z' := by
  cases g with
  | halt => contradiction
  | go q =>
    simp only [Gate.step,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨_,rfl,Works.none b⟩
  | push i u q =>
    simp only [Gate.step,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨_,rfl,push_works b⟩
  | pop i q =>
    simp only [Gate.step,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨_,rfl,pop_works b⟩
  | branch i f q r =>
    simp only [Gate.step,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨_,?_,Works.none b⟩
    rw [action,visible,test_tag]

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
