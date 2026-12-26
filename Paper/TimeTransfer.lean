import Paper.TimeWire

/-! # A linear deadline for the round trip to a marked stack -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd} {u : Bool}

theorem shuttle (a : Slot i S) (b : Writes T c) (e : S 0=T 0)
    (j0 : (S 0).length=j) (hx : x<2^k) (hy : 0<y)
    (endRun : Tick m (receive j c) (T x++[y]) t) :
    ∃ r, Tick (5*k+1) (send i j) (S x++[y]) r ∧
      Tick (7*k+m) (receive j c) r t := by
  have l : (T 0).length=j := e ▸ j0
  induction k generalizing x y m with
  | zero =>
    have z : x=0 := by simpa using hx
    subst x
    refine ⟨_,.done ?_,?_⟩
    · rw [(a.append [y]).atPos]; rfl
    simpa [e] using endRun
  | succ k ih =>
    by_cases z : x=0
    · subst x
      refine ⟨_,Tick.mono (.done ?_) (by omega),?_⟩
      · rw [(a.append [y]).atPos]; rfl
      rw [e];exact endRun.mono (by omega)
    have d : Peek.more.eval (get (T (x/2)++[top (low x) y]) j) := by
      rw [← (b.1 (x/2)).trans l,(Slot.endSlot _).atPos]
      exact decide_eq_true (show 1<top (low x) y by unfold top;omega)
    rw [pow_succ] at hx
    have w := Tick.again d (receive_bit (x:=x) (y:=y) b l) endRun
    obtain ⟨r,r₁,r₂⟩ := ih (x:=x/2) (by omega) (by unfold top;omega) w
    refine ⟨r,(Tick.again ?_ (send_bit a j0) r₁).mono (by omega),r₂.mono (by omega)⟩
    rw [(a.append _).atPos]; exact decide_eq_true z

theorem route_to (a : Slot i S) (b : Writes T c) (e : S 0=T 0)
    (j0 : (S 0).length=j) (hx : x<2^k) :
    Tick (12*k+7) (route i j c) (S x) (T x) := by
  have h : (T x).length=j := by rw [b.1 x,← e,j0]
  have g : Tick 1 (receive j c) (T x++[1]) (T x++[1]) :=
    .done (by rw [← h,(Slot.endSlot _).atPos];rfl)
  obtain ⟨r,w,u⟩ := shuttle a b e j0 hx (by decide) g
  have v : Tick 1 (.push j true) (S x++[0]) (S x++[1]) := by
    rw [← (a.size x).trans j0]
    exact place (Slot.endSlot _) true 0
  have z : Tick 1 (.pop j) (T x++[1]) (T x++[0]) := by
    rw [← h]
    exact pick (Slot.endSlot _) 1
  exact .pad ((v.seq (w.seq (u.seq z))).mono (by omega))

end WilliamsSSE.Paper.Fast
end
