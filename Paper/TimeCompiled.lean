import Paper.TimeSite

/-! # Compiling an execution deadline -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {P : Cmd} {u : Bool} {l r : List Cmd} {e : Peek}

theorem Tick.simulate (h : Tick m p s t) (a : Site P p l) :
    Spent (compile P) m (pos P (p::l) s) (pos P l t) := by
  induction h generalizing l with
  | skip => exact go a rfl
  | grow => rw [pos_pad];exact go a rfl
  | cut => rw [pos_pad];exact go a rfl
  | push => exact digit_up a
  | pop => exact digit_down a
  | pad _ ih => simpa only [pos_pad] using ih a
  | @seq i j p q s t r _ _ ih jh =>
    have c := go (r:=p::q::l) (s:=s) a rfl
    exact ((c.join (ih a.seq.1)).join (jh a.seq.2)).mono (by omega)
  | @yes d i p q s t e z _ ih =>
    have c := test_yes (r:=p::l) (l':=q::l) a rfl a.branch.1 z
    exact (c.join (ih a.branch.2.1)).mono (by omega)
  | @no d i p q s t e z _ ih =>
    have c := test_no (r:=q::l) (l':=p::l) a rfl a.branch.1 z
    exact (c.join (ih a.branch.2.2)).mono (by omega)
  | @done i p s e z =>
    exact test_no (l':=p::.loop i e p::l) a rfl a.loop.1 z
  | @again i j k p s t r e z _ _ ih jh =>
    have c := test_yes (r:=p::.loop k e p::l) (l':=l) a rfl a.loop.1 z
    exact ((c.join (ih a.loop.2)).join (jh a)).mono (by omega)
  | mono _ r ih => exact (ih a).mono r

theorem Tick.execute (h : Tick m p [x] [y]) :
    Spent (compile p) m ((compile p).start x) (pos p [] [y]) :=
  h.simulate (P:=p) (l:=[]) ⟨Finset.subset_insert ..,le_rfl⟩

end WilliamsSSE.Paper.Fast
end
