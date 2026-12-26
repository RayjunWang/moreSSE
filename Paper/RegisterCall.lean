import Paper.RegisterExecution

/-! # Sequential and branching calls -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m t k l d x y z : ℕ} {a b c : Result} {E : Env} {e : Tape}

theorem Valid.mono (v : Valid m t a y) (h : t≤k) : Valid m k a y :=
  ⟨v.1,v.2.1.trans h,v.2.2.trans (Nat.pow_le_pow_right (by omega) h)⟩

theorem Fits.mono (h : Fits m t E e) (q : t≤k) : Fits m k E e := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (fun i y r => (a i y r).mono q) ih

theorem Fits.tail (h : Fits m t E e) : Fits m t E.tail e.tail := by
  cases h with
  | nil => exact .nil
  | cons _ t => exact t

theorem Fits.read {E₀ : Env} {M : Cells} (h : Fits m t (M::E₀) e) (r : M x y) :
    Valid m t (Tape.read e x) y := by
  cases h with
  | cons a _ => exact a _ _ r

theorem Valid.one (m t y : ℕ) : Valid m (t+1) (.one y) y :=
  ⟨rfl,Nat.le_add_left ..,Nat.one_le_pow _ _ (by omega)⟩

theorem Valid.step (q : a.value=y) (r : a.height ≤ t)
    (s : a.calls ≤ (m+3)*(m+4)^t) : Valid m (t+1) a.next y := by
  refine ⟨q,Nat.succ_le_succ r,?_⟩
  change a.calls+1 ≤ _
  rw [pow_succ',show m+4=m+3+1 from rfl,add_mul,one_mul]
  exact Nat.add_le_add s (Nat.one_le_pow _ _ (by omega))

theorem Valid.pair (v : Valid m t a x) (w : Valid m t b y) :
    Valid m (t+1) (a.thenDo b).next y := by
  refine step w.1 (max_le v.2.1 w.2.1) ?_
  change a.calls+b.calls ≤ _
  apply (Nat.add_le_add v.2.2 w.2.2).trans
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Valid.bin (o : Op) (v : Valid m t a x) (w : Valid m t b y) :
    Valid m (t+1) (a.mix b o) (o.apply x y) :=
  ⟨congrArg₂ o.apply v.1 w.1,(v.pair w).2⟩

theorem Valid.three (v : Valid m t a x) (w : Valid m t b y) (u : Valid m t c z) :
    Valid m (t+1) (a.thenDo (b.thenDo c)).next z := by
  refine step u.1 (max_le v.2.1 (max_le w.2.1 u.2.1)) ?_
  change a.calls+(b.calls+c.calls) ≤ _
  apply (Nat.add_le_add v.2.2 (Nat.add_le_add w.2.2 u.2.2)).trans
  rw [← two_mul,add_comm,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Valid.next (v : Valid m t a x) : Valid m (t+1) a.next x :=
  step v.1 v.2.1 (v.2.2.trans (Nat.le_mul_of_pos_left _ (by omega)))

end WilliamsSSE.Paper.Machine
end
