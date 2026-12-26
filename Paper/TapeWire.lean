import Paper.TapeSlot

/-! # Sending and receiving digits through a marked auxiliary stack -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd}

def low (x : ℕ) : Bool := decide (x%2=1)

theorem split (x : ℕ) : top (low x) (x/2)=x := by
  by_cases h : x%2=1
  · simp [low,top,h]; omega
  simp [low,top,h]; omega

@[simp] theorem low_top (u : Bool) (x : ℕ) : low (top u x)=u := by
  cases u <;> simp [low,top]

@[simp] theorem drop_top (u : Bool) (x : ℕ) : top u x/2=x := by
  cases u <;> simp [top]; omega

def transfer (i : ℕ) (c : Bool → Cmd) : Cmd :=
  .seq (.branch i .odd (c true) (c false)) (.pop i)

theorem Exec.transfer_step (h : Exec m (c (low (get s i))) s t) (v : Exec m (.pop i) t r) :
    Exec m (transfer i c) s r := by
  refine .seq ?_ v
  change Exec m (c (Peek.odd.eval (get s i))) s t at h
  cases a : Peek.odd.eval (get s i) with
  | false => rw [a] at h; exact .no a h
  | true => rw [a] at h; exact .yes a h

def send (i j : ℕ) := Cmd.loop i .nonempty (transfer i (.push j))
def receive (j : ℕ) (c : Bool → Cmd) := Cmd.loop j .more (transfer j c)

theorem Slot.send_step (h : Slot i S) (hj : (S 0).length=j) (v : top (low x) y≤m) :
    Exec m (transfer i (.push j)) (S x++[y]) (S (x/2)++[top (low x) y]) := by
  apply Exec.transfer_step (t:=S x++[top (low x) y])
  · rw [(h.append [y]).atPos]
    rw [← (h.size x).trans hj]
    exact (Slot.endSlot (S x)).put v
  exact (h.append _).drop x

theorem Emit.receive_step (h : Emit T c) (hj : (T 0).length=j) (v : x≤m) :
    Exec m (transfer j c) (T (x/2)++[top (low x) y]) (T x++[y]) := by
  apply Exec.transfer_step (t:=T x++[top (low x) y])
  · rw [← (h.1 (x/2)).trans hj,(Slot.endSlot _).atPos,low_top]
    have a := h.2 [top (low x) y] (low x) m (x/2) (by rw [split];exact v)
    rwa [split] at a
  rw [← (h.1 x).trans hj]
  have a := (Slot.endSlot (T x)).drop (m:=m) (top (low x) y)
  rwa [drop_top] at a

end Bit

end WilliamsSSE.Paper.Machine
end
