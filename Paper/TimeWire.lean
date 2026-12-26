import Paper.TimeCompiled

/-! # The cost of moving one digit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd} {u : Bool}

theorem place (h : Slot i S) (u : Bool) (x : ℕ) :
    Tick 1 (.push i u) (S x) (S (top u x)) := by
  obtain ⟨a,b,rfl,h⟩ := h
  rw [h,h]
  exact .push

theorem pick (h : Slot i S) (x : ℕ) : Tick 1 (.pop i) (S x) (S (x/2)) := by
  obtain ⟨a,b,rfl,h⟩ := h
  rw [h,h]
  exact .pop

def Writes (T : ℕ → List ℕ) (c : Bool → Cmd) :=
  (∀ x, (T x).length=(T 0).length) ∧
  ∀ (t : List ℕ) (u : Bool) (x : ℕ), Tick 3 (c u) (T x++t) (T (top u x)++t)

theorem write_one (h : Slot i S) : Writes S (.push i) :=
  ⟨h.size,fun t u x => (place (h.append t) u x).mono (by decide)⟩

theorem write_pair (t : List ℕ) :
    Writes (fun x => x::x::t) (fun u => .seq (.push 0 u) (.push 1 u)) := by
  refine ⟨fun _ => rfl,fun r u x => ?_⟩
  exact .seq (place (Slot.head (x::(t++r))) u x) (place ((Slot.head (t++r)).tail _) u x)

theorem Tick.transfer (h : Tick k (c (low (get s i))) s t) (v : Tick 1 (.pop i) t r) :
    Tick (k+3) (Machine.Bit.transfer i c) s r := by
  refine .seq (i:=k+1) (j:=1) ?_ v
  change Tick k (c (Peek.odd.eval (get s i))) s t at h
  cases a : Peek.odd.eval (get s i) with
  | false => rw [a] at h; exact .no a h
  | true => rw [a] at h; exact .yes a h

theorem send_bit (h : Slot i S) (hj : (S 0).length=j) :
    Tick 4 (transfer i (.push j)) (S x++[y]) (S (x/2)++[top (low x) y]) := by
  apply Tick.transfer (k:=1) (t:=S x++[top (low x) y])
  · rw [(h.append [y]).atPos,← (h.size x).trans hj]
    exact place (Slot.endSlot (S x)) _ _
  exact pick (h.append _) x

theorem receive_bit (h : Writes T c) (hj : (T 0).length=j) :
    Tick 6 (transfer j c) (T (x/2)++[top (low x) y]) (T x++[y]) := by
  apply Tick.transfer (k:=3) (t:=T x++[top (low x) y])
  · rw [← (h.1 (x/2)).trans hj,(Slot.endSlot _).atPos,low_top]
    have a := h.2 [top (low x) y] (low x) (x/2)
    rwa [split] at a
  rw [← (h.1 x).trans hj]
  have a := pick (Slot.endSlot (T x)) (top (low x) y)
  rwa [drop_top] at a

end WilliamsSSE.Paper.Fast
end
