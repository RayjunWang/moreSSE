import Paper.TapeCode

/-! # Raising the storage allowance and reserving a leading stack -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}

theorem Exec.mono (v : Exec m p s t) (h : m ≤ b) : Exec b p s t := by
  induction v with
  | skip => exact .skip
  | grow => exact .grow
  | cut => exact .cut
  | push a => exact .push (a.trans h)
  | pop => exact .pop
  | pad _ a => exact .pad a
  | seq _ _ a c => exact .seq a c
  | yes e _ a => exact .yes e a
  | no e _ a => exact .no e a
  | done e => exact .done e
  | again e _ _ a c => exact .again e a c

@[simp] theorem first : get (x::s) 0 = x := rfl
@[simp] theorem second : get (x::s) (i+1) = get s i := rfl

theorem Exec.under (v : Exec m p s t) (x : ℕ) : Exec m p.under (x::s) (x::t) := by
  induction v with
  | skip => exact .skip
  | grow => exact .grow
  | @cut s => exact .cut (s:=x::s)
  | @push a _ _ _ h => exact .push (a:=x::a) h
  | @pop a _ _ => exact .pop (a:=x::a)
  | pad _ a => exact .pad a
  | seq _ _ a c => exact .seq a c
  | yes e _ a => exact .yes e a
  | no e _ a => exact .no e a
  | done e => exact .done e
  | again e _ _ a c => exact .again e a c

theorem Exec.zero (v : Exec m p (s++[0]) (t++[0])) : Exec m p s t := .pad v

theorem Exec.loop {a : ℕ → List ℕ} {e : Peek}
    (h : ∀ j, j<d → e.eval (get (a j) i)) (f : e.eval (get (a d) i) = false)
    (v : ∀ j, j<d → Exec m p (a j) (a (j+1))) :
    Exec m (.loop i e p) (a 0) (a d) := by
  suffices ∀ z j : ℕ, z+j=d → Exec m (.loop i e p) (a j) (a d) from
    this d 0 (Nat.add_zero _)
  intro z
  induction z with
  | zero =>
    intro j jh
    rw [show j=d by omega]
    exact .done f
  | succ z ih =>
    intro j jh
    exact .again (h j (by omega)) (v j (by omega)) (ih _ (by omega))

end Bit

end WilliamsSSE.Paper.Machine
end
