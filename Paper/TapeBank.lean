import Paper.TapeLabels

/-! # Zero padding and updating a bank of stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {p q : Cmd} {l r : List Cmd} {s t w : List ℕ}

theorem get_pad (s : List ℕ) (i : ℕ) : get (s++[0]) i=get s i := by
  induction s generalizing i with
  | nil => cases i <;> simp [get]
  | cons x s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem get_change (s : List ℕ) (x y : ℕ) (e : i≠s.length) :
    get (s++x::t) i=get (s++y::t) i := by
  induction s generalizing i with
  | nil =>
    cases i with
    | zero => exact False.elim (e rfl)
    | succ i => rfl
  | cons a s ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using e)

theorem bank_pad (k : ℕ) (s : List ℕ) : bank k (s++[0]) = bank k s :=
  funext (fun i => get_pad s i.val)

theorem bank_change (h : s.length≤width p) (t : List ℕ) (x y : ℕ) :
    Function.update (bank (width p) (s++x::t)) (index p s.length) y =
      bank (width p) (s++y::t) := by
  funext i
  by_cases w : i=index p s.length
  · subst i
    rw [Function.update_self]
    simp [bank,index_val h,get]
  rw [Function.update_of_ne w]
  exact get_change _ _ _ (fun e => w (Fin.ext (e.trans (index_val h).symm)))

theorem bank_read (h : s.length≤width p) (t : List ℕ) (x : ℕ) :
    bank (width p) (s++x::t) (index p s.length)=x := by simp [bank,index_val h,get]

def FitsBank (p : Cmd) (m : ℕ) (s : List ℕ) := ∀ i, bank (width p) s i≤m

theorem FitsBank.set (h : s.length≤width p) (w : FitsBank p m (s++x::t)) (v : y≤m) :
    FitsBank p m (s++y::t) := by
  unfold FitsBank
  rw [← bank_change h t x y]
  intro i
  by_cases e : i=index p s.length
  · rw [e,Function.update_self]; exact v
  rw [Function.update_of_ne e]; exact w _

@[simp] theorem pos_pad : pos p l (s++[0])=pos p l s := by simp [pos,bank_pad]

@[simp] theorem fits_pad : FitsBank p m (s++[0]) ↔ FitsBank p m s := by
  simp [FitsBank,bank_pad]

end Bit

end WilliamsSSE.Paper.Machine
end
