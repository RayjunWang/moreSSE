import Paper.TimeExchange

/-! # Carry and borrow in linear time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd} {u : Bool}

theorem refill_step (v : (follows u).eval x) (a : Legal u x)
    (q : Tick m (refill u) (changeBy u x::y::s) t) :
    Tick (3+m+1) (refill u) (changeBy u (x/2)::top true y::s) t := by
  obtain ⟨_,_,e⟩ := carried v a
  refine .again (i:=3) (by simp [Machine.Bit.get,Peek.eval,top])
    (.seq (i:=1) (j:=1) (.pop (a:=[changeBy u (x/2)])) ?_) q
  rw [drop_top,← e]
  exact .push (a:=[])

theorem update (a : Legal u x) (v : x<2^k)
    (q : Tick m (refill u) (changeBy u x::y::s) t) :
    ∃ r, Tick (4*k+1) (strips u) (x::y::s) r ∧ Tick (4*k+4+m) (.seq (turn u) (refill u)) r t := by
  induction k generalizing x y m with
  | zero =>
    have h : x=0 := by simpa using v
    subst x
    have e : u=true := by simpa [Legal] using a
    subst u
    have b : Tick 3 (turn true) (0::y::s) (changeBy true 0::y::s) :=
      .seq (i:=1) (j:=1) (.pop (a:=[])) (.push (a:=[]))
    exact ⟨_,.done rfl,(b.seq q).mono (by omega)⟩
  | succ k ih =>
    cases e : (follows u).eval x with
    | false =>
      have b : Tick 3 (turn u) (x::y::s) (changeBy u x::y::s) := by
        rw [← direct e]
        exact .seq (i:=1) (j:=1) (.pop (a:=[])) (.push (a:=[]))
      exact ⟨_,.mono (.done e) (by omega),(b.seq q).mono (by omega)⟩
    | true =>
      rw [pow_succ] at v
      obtain ⟨r,h,l⟩ := ih (carried e a).2.1 (by omega) (refill_step e a q)
      refine ⟨r,?_,l.mono (by omega)⟩
      have z : Tick 3 (.seq (.pop 0) (.push 1 true))
          (x::y::s) ((x/2)::top true y::s) :=
        .seq (i:=1) (j:=1) (.pop (a:=[])) (.push (a:=[x/2]))
      exact (Tick.again e z h).mono (by omega)

theorem count_step (a : Legal u x) (h : x<2^k) :
    Tick (8*k+7) (count u) (x::0::s) (changeBy u x::0::s) := by
  have z : Tick 1 (refill u) (changeBy u x::0::s) (changeBy u x::0::s) := .done rfl
  obtain ⟨_,p,q⟩ := update a h z
  exact (p.seq q).mono (by omega)

end WilliamsSSE.Paper.Fast
end
