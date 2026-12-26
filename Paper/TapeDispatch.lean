import Paper.TapeThrough

/-! # Moving or copying an entire stack, one bit at a time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd}

def route (i j : ℕ) (c : Bool → Cmd) : Cmd :=
  .seq (.push j true) (.seq (send i j) (.seq (receive j c) (.pop j)))

theorem Slot.route_to (a : Slot i S) (b : Emit T c) (e : S 0=T 0)
    (j0 : (S 0).length=j) (v : 4*x+2 ≤ m) :
    Exec m (route i j c) (S x) (T x) := by
  have h : (T x).length=j := by rw [b.1 x,← e,j0]
  have g : Exec m (receive j c) (T x++[1]) (T x++[1]) :=
    .done (by rw [← h,(Slot.endSlot _).atPos];rfl)
  obtain ⟨r,w,u⟩ := shuttle a b e j0 x (by decide) (by omega) g
  refine .pad (.seq (t:=S x++[1]) ?_ (.seq w (.seq u ?_)))
  · rw [← (a.size x).trans j0]
    exact (Slot.endSlot _).put (u:=true) (x:=0) (by change 1≤m;omega)
  rw [← h]
  exact (Slot.endSlot _).drop 1

theorem Slot.move (a : Slot i S) (b : Slot k T) (e : S 0=T 0)
    (j0 : (S 0).length=j) (v : 4*x+2 ≤ m) :
    Exec m (route i j (.push k)) (S x) (T x) :=
  a.route_to b.emit e j0 v

theorem Exec.duplicate (v : 4*x+2≤m) (h : s.length=d) :
    Exec m (route 0 (d+2) (fun u => .seq (.push 0 u) (.push 1 u)))
      (x::0::s) (x::x::s) :=
  (Slot.head _).route_to (Emit.double s) rfl (by simp [h]) v

end Bit

end WilliamsSSE.Paper.Machine
end
