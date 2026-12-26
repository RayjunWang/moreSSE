import Paper.TimeTransfer

/-! # Linear deadlines for stack copying, permutation and disposal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd} {u : Bool}

theorem move (a : Slot i S) (b : Slot d T) (e : S 0=T 0)
    (j0 : (S 0).length=j) (hx : x<2^k) :
    Tick (12*k+7) (route i j (.push d)) (S x) (T x) :=
  route_to a (write_one b) e j0 hx

theorem duplicate (v : x<2^k) (h : s.length=d) :
    Tick (12*k+7) (route 0 (d+2) (fun u => .seq (.push 0 u) (.push 1 u)))
      (x::0::s) (x::x::s) :=
  route_to (Slot.head _) (write_pair s) rfl (by simp [h]) v

theorem exchange_heads (a : x<2^k) (b : y<2^k) (h : s.length=d) :
    Tick (36*k+23) (exchange d) (x::y::s) (y::x::s) := by
  subst d
  have p := move (Slot.head (y::(s++[0]))) (((Slot.endSlot s).tail y).tail 0)
    rfl (j:=s.length+3) (by simp) a
  have q := move ((Slot.head (s++[x])).tail 0) (Slot.head (0::(s++[x])))
    rfl (j:=s.length+3) (by simp) b
  have r := move (((Slot.endSlot s).tail 0).tail y) ((Slot.head (s++[0])).tail y)
    rfl (j:=s.length+3) (by simp) a
  exact .pad ((p.seq (q.seq r)).mono (by omega))

theorem clear_head (a : x<2^k) : Tick (2*k+1) clear (x::s) (0::s) := by
  induction k generalizing x with
  | zero =>
    rw [show x=0 by simpa using a]
    exact .done rfl
  | succ k ih =>
    by_cases z : x=0
    · subst x;exact .mono (.done rfl) (by omega)
    rw [pow_succ] at a
    exact (Tick.again (s:=x::s) (e:=.nonempty) (k:=0) (decide_eq_true z) (.pop (a:=[])) (ih (x:=x/2)
      (by omega))).mono (by omega)

end WilliamsSSE.Paper.Fast
end
