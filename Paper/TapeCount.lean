import Paper.TapeCarry

/-! # The bit and scratch cost of a counter update -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {u : Bool}

theorem update (a : Legal u x) (v : max 1 (2*x)*(y+1)≤m)
    (q : Exec m (refill u) (changeBy u x::y::s) t) :
    ∃ r, Exec m (strips u) (x::y::s) r ∧ Exec m (.seq (turn u) (refill u)) r t := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    have w : changeBy u x ≤ m :=
      (spare _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans v)
    cases e : (follows u).eval x with
    | false =>
      refine ⟨_,.done e,.seq (.seq (.pop (a:=[])) ?_) q⟩
      rw [← direct e]
      exact .push (a:=[]) ((direct e).trans_le w)
    | true =>
      obtain ⟨p,b,_⟩ := carried e a
      have v' : max 1 (2*(x/2))*(top true y+1)≤m := by
        apply le_trans _ v
        calc
          _ ≤ x*(2*(y+1)) := Nat.mul_le_mul (by omega) (by simp [top];omega)
          _ = 2*x*(y+1) := by rw [← Nat.mul_assoc,Nat.mul_comm x 2]
          _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
      have z : top true y ≤ m :=
        le_trans (Nat.le_succ _) ((Nat.le_mul_of_pos_left _ (by omega)).trans v')
      obtain ⟨r,h,l⟩ := ih (x/2) (by omega) b v' (refill_step e a w q)
      exact ⟨r,.again e (.seq (.pop (a:=[])) (.push (a:=[x/2]) z)) h,l⟩

theorem Exec.count_step (a : Legal u x) (h : 2*x+1 ≤ m) :
    Exec m (count u) (x::0::s) (changeBy u x::0::s) := by
  have z : Exec m (refill u) (changeBy u x::0::s) (changeBy u x::0::s) := .done rfl
  obtain ⟨_,p,q⟩ := update a (by simpa using (show max 1 (2*x)≤m by omega)) z
  exact .seq p q

end Bit

end WilliamsSSE.Paper.Machine
end
