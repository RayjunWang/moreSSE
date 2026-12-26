import Paper.ExplicitController

/-! # Front-end configurations and the input stack -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

def front (k : ℕ) (q : State R T) (x : ℕ) : Point (State R T) k := (q,bank k [x])

theorem first (k x : ℕ) : bank k [x] 0 = x := rfl

theorem set (k x y : ℕ) : Function.update (bank k [x]) 0 y = bank k [y] := by
  funext j
  by_cases h : j = 0
  · rw [h,Function.update_self,first]
  rw [Function.update_of_ne h]
  have v : j.val ≠ 0 := fun a => h (Fin.ext a)
  simp [bank,get,v]

theorem fit (b : x ≤ m) (q : State R T) : Within m (front k q x) := by
  intro i
  by_cases h : i = 0
  · subst i
    exact b
  have v : i.val ≠ 0 := fun a => h (Fin.ext a)
  simp [front,bank,get,v]

theorem next_scan (p : Read x n c y) (h : n < T) (b : y ≠ 0) :
    (device M T a).step (front k (.scan (idx T c)) y) =
      some (front k (.read (idx T c)) y) := by
  have e : c < 2^T := p.bounds.2.trans_le (Nat.pow_le_pow_right (by decide) h)
  have q : Peek.nonempty.eval y = true := decide_eq_true b
  simp only [Device.step,device,front,idx_val p h.le,if_pos e,Gate.step,first,q,↓reduceIte]

theorem next_read (p : Read x n c y) (h : n ≤ T) :
    (device M T a).step (front k (.read (idx T c)) y) =
      some (front k (.take (idx T (top (oddBit y) c))) y) := by
  have e : Peek.odd.eval y = oddBit y := rfl
  simp only [Device.step,device,front,idx_val p h,Gate.step,first,e]
  cases oddBit y <;> rfl

theorem next_pop (c : Index T) :
    (device M T a).step (front k (.take c) y) =
      some (front k (.scan c) (y/2)) := by
  simp only [Device.step,device,front,Gate.step,first,set]

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
