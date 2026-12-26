import Paper.TapeWire

/-! # A bounded round trip through a reversed bit string -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd}

theorem shuttle (a : Slot i S) (b : Emit T c) (e : S 0=T 0)
    (j0 : (S 0).length=j) (x : ℕ) (hy : 0<y) (v : max 1 (2*x)*(y+1)≤m)
    (endRun : Exec m (receive j c) (T x++[y]) t) :
    ∃ r, Exec m (send i j) (S x++[y]) r ∧ Exec m (receive j c) r t := by
  have l : (T 0).length=j := e ▸ j0
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases k : x=0
    · subst x
      refine ⟨_,.done ?_,?_⟩
      · rw [(a.append [y]).atPos]; rfl
      rwa [e]
    have z : 2*top (low x) y ≤ 4*y+2 := by
      cases low x <;> simp [top] <;> omega
    have o : 0<top (low x) y := by unfold top;omega
    have v' : max 1 (2*(x/2)) * (top (low x) y+1) ≤ m := by
      apply le_trans _ v
      calc
        _ ≤ x*(2*(y+1)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2*x*(y+1) := by rw [← Nat.mul_assoc,Nat.mul_comm x 2]
        _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
    have w : top (low x) y ≤ m :=
      le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ (by omega)).trans v')
    have u : x ≤ m := le_trans (by omega : x≤max 1 (2*x))
      ((Nat.le_mul_of_pos_right _ (by omega)).trans v)
    have p := b.receive_step (y:=y) l u
    have d : Peek.more.eval (get (T (x/2)++[top (low x) y]) j) := by
      rw [← (b.1 (x/2)).trans l,(Slot.endSlot _).atPos]
      exact decide_eq_true (show 1<top (low x) y by unfold top;omega)
    obtain ⟨r,r₁,r₂⟩ := ih (x/2) (by omega) o v' (.again d p endRun)
    refine ⟨r,.again ?_ (a.send_step j0 w) r₁,r₂⟩
    rw [(a.append _).atPos]; exact decide_eq_true k

end Bit

end WilliamsSSE.Paper.Machine
end
