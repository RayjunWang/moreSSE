import Paper.ChartTail

/-!
# The two eventual boundary sequences are recovered at a finite cut
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

def atTime (a : ℕ) (p : Matrix I J ℕ) (n : ℕ) := if n = a then p else 0

theorem timed (a : ℕ) (p : Matrix I J ℕ) : FiniteList (atTime a p) :=
  ⟨a+1, fun _ h => if_neg (by omega)⟩

theorem conv_single [Fintype J] (a : ℕ) (p : Matrix I J ℕ)
    (g : ℕ → Matrix J K ℕ) (n : ℕ) :
    conv (atTime a p) g n = if a ≤ n then p * g (n-a) else 0 := by
  have e (i : ℕ) : atTime a p i * g (n-i) = if i = a then p * g (n-i) else 0 := by
    unfold atTime
    split <;> simp
  simp [conv,e]

theorem single_leave [Fintype J] [DecidableEq J] (b : ℕ) (p : Matrix J I ℕ)
    (C : Matrix J J ℕ) (n : ℕ) :
    leave (atTime b p) C n = if b ≤ n then C^(n-b) * p else 0 := by
  rw [leave,reflect]
  have e (i : ℕ) : C^(n-i) * atTime b p i = if i = b then C^(n-i) * p else 0 := by
    unfold atTime
    split <;> simp
  simp [e]

variable [Fintype J] [DecidableEq J] {P : Chart I J}

def recover (P : Chart I J) (u v : ℕ) :=
  expand (direct P u v) (atTime u (P.enter u)) (atTime v (P.leave v)) P.graph

theorem recover_enter (h : Tails P u v) (e : u ≤ i) :
    (recover P u v).enter i = P.enter i := by
  change enter (atTime u (P.enter u)) P.graph i = _
  rw [enter,conv_single,if_pos e]
  induction i,e using Nat.le_induction with
  | base => rw [Nat.sub_self,pow_zero,Matrix.mul_one]
  | succ i hi ih => rw [Nat.succ_sub hi,pow_succ,← Matrix.mul_assoc,ih,h.left i hi]

theorem recover_leave (h : Tails P u v) (e : v ≤ j) :
    (recover P u v).leave j = P.leave j := by
  change leave (atTime v (P.leave v)) P.graph j = _
  rw [single_leave,if_pos e]
  induction j,e using Nat.le_induction with
  | base => rw [Nat.sub_self,pow_zero,Matrix.one_mul]
  | succ j hj ih => rw [Nat.succ_sub hj,pow_succ',Matrix.mul_assoc,ih,h.right j hj]

end WilliamsSSE.Paper.Cuts.FiniteChart
end
