import Paper.TapeSite

/-! # Compiling bounded computations to single-bit instructions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {p q : Cmd} {l r : List Cmd} {s t w : List ℕ}
variable {u : Bool} {e : Peek} {P : Cmd}

theorem Site.push (a : Site P (.push s.length u) l)
    (b : FitsBank P m (s++x::t)) (v : top u x≤m) :
    Reaches (compile P) m (pos P (.push s.length u::l) (s++x::t))
      (pos P l (s++top u x::t)) := by
  have h : s.length≤width P := a.size
  refine .one b ?_ (b.set h v)
  rw [a.step,dispatch,Gate.step,bank_read h,bank_change h];rfl

theorem Site.pop (a : Site P (.pop s.length) l)
    (b : FitsBank P m (s++x::t)) :
    Reaches (compile P) m (pos P (.pop s.length::l) (s++x::t))
      (pos P l (s++(x/2)::t)) := by
  have h : s.length≤width P := a.size
  have g := b (index P s.length)
  rw [bank_read h] at g
  refine .one b ?_ (b.set h ((Nat.div_le_self ..).trans g))
  rw [a.step,dispatch,Gate.step,bank_read h,bank_change h];rfl

theorem Exec.simulate (h : Exec m p s t) (a : Site P p l) (b : FitsBank P m s) :
    Reaches (compile P) m (pos P (p::l) s) (pos P l t) := by
  induction h generalizing l with
  | skip => exact a.go b rfl
  | grow => rw [pos_pad]; exact a.go b rfl
  | cut => rw [pos_pad]; exact a.go (fits_pad.mp b) rfl
  | push v => exact a.push b v
  | pop => exact a.pop b
  | pad _ ih => simpa only [pos_pad] using ih a (fits_pad.mpr b)
  | @seq p q s t r _ _ ih jh =>
    have c := a.go (r:=p::q::l) b rfl
    have d := ih a.seq.1 b
    exact (c.join d).join (jh a.seq.2 d.right)
  | @yes p q s t i e z _ ih =>
    exact (a.yes (r:=p::l) (l':=q::l) b rfl a.branch.1 z).join (ih a.branch.2.1 b)
  | @no p q s t i e z _ ih =>
    exact (a.no (r:=q::l) (l':=p::l) b rfl a.branch.1 z).join (ih a.branch.2.2 b)
  | @done p s i e z =>
    exact a.no (l':=p::.loop i e p::l) b rfl a.loop.1 z
  | @again p s t r i e z _ _ ih jh =>
    have c := a.yes (r:=p::.loop i e p::l) (l':=l) b rfl a.loop.1 z
    have d := ih a.loop.2 b
    exact (c.join d).join (jh a d.right)

end Bit

end WilliamsSSE.Paper.Machine
end
