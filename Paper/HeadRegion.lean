import Paper.HeadLocal

/-! # The untouched region and the unread part of the input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open List
variable {Q : Type} {k n s t : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

def Unwritten (s : ℕ) (work : Work k) :=
  ∀ i j, s ≤ j → (work i).cells j = .blank

structure Region (w : List Bool) (s : ℕ) (p : Frame Q k) : Prop where
  suffix : p.input <:+ w
  unused : Unwritten s p.work

theorem Region.start (w : List Bool) (s : ℕ) (D : Program Q k) :
    Region w s (D.start w) :=
  ⟨List.suffix_rfl,fun _ _ _ => rfl⟩

theorem Unwritten.edit {work : Work k} (a : Unwritten s work) (l : Inside s work)
    (u : Edit k) : Unwritten s (change work u) := by
  rcases u with _|⟨i,b,d⟩
  · exact a
  intro j c hc
  rw [change]
  by_cases h : j=i
  · subst j
    rw [Function.update_self]
    have e : c ≠ (work i).pos := (lt_of_lt_of_le (l i) hc).ne'
    change Function.update (work i).cells (work i).pos b c = _
    rw [Function.update_of_ne e]
    exact a _ _ hc
  rw [Function.update_of_ne h]
  exact a _ _ hc

theorem Region.advance (a : Region w s p) (l : Inside s p.work) (m : D.step p = some q) :
    Region w s q := by
  rw [Program.step] at m
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp m
  refine ⟨?_,a.unused.edit l _⟩
  change (if v.2.1 then p.input.tail else p.input) <:+ w
  split
  · exact (List.tail_suffix _).trans a.suffix
  exact a.suffix

theorem same_suffix {x y : List Bool} (u : x <:+ w) (v : y <:+ w)
    (e : x.length = y.length) : x = y := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,t⟩ := v
  have f := congrArg List.length t
  rw [List.length_append,List.length_append,e] at f
  have h : b.length = a.length := Nat.add_right_cancel f
  have g := congrArg (List.drop b.length) t
  rw [List.drop_left,h,List.drop_left] at g
  exact g.symm

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
