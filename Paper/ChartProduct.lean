import Paper.CutTails

/-!
# Coefficient products for rectangular matrices with independent lengths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

/-- The arguments of conv start at degree zero. For a list encoding
positive lengths, the same index is one less than its edge length. -/
def conv [Fintype J] (f : ℕ → Matrix I J ℕ) (g : ℕ → Matrix J K ℕ) (n : ℕ) :=
  ∑ a ∈ range (n+1), f a * g (n-a)

def shift (f : ℕ → Matrix I J ℕ) : ℕ → Matrix I J ℕ
  | 0 => 0
  | n+1 => f n

theorem reflect [Fintype J] (f : ℕ → Matrix I J ℕ) (g : ℕ → Matrix J K ℕ) (n : ℕ) :
    conv f g n = ∑ b ∈ range (n+1), f (n-b) * g b := by
  rw [conv,← sum_range_reflect (fun a => f a * g (n-a)) (n+1)]
  refine sum_congr rfl (fun k hk => ?_)
  have h := mem_range.mp hk
  simp only [Nat.add_sub_cancel,show n-(n-k) = k by omega]

def enter [Fintype J] [DecidableEq J] (A : ℕ → Matrix I J ℕ) (C : Matrix J J ℕ) :=
  conv A (fun a => C^a)

def leave [Fintype J] [DecidableEq J] (B : ℕ → Matrix J I ℕ) (C : Matrix J J ℕ) :=
  conv (fun b => C^b) B

def expand [Fintype J] [DecidableEq J] (Q : ℕ → Matrix I I ℕ)
    (A : ℕ → Matrix I J ℕ) (B : ℕ → Matrix J I ℕ) (C : Matrix J J ℕ) : Chart I J where
  F n := Q n + shift (conv A (leave B C)) n
  enter := enter A C
  leave := leave B C
  graph := C

theorem enter_next [Fintype J] [DecidableEq J]
    (A : ℕ → Matrix I J ℕ) (C : Matrix J J ℕ) (n : ℕ) :
    enter A C (n+1) = enter A C n * C + A (n+1) := by
  unfold enter conv
  rw [sum_range_succ, Nat.sub_self]
  dsimp only
  rw [pow_zero,Matrix.mul_one,Matrix.sum_mul]
  refine congrArg (· + A (n+1)) (sum_congr rfl (fun i hi => ?_))
  rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega,
    pow_succ,Matrix.mul_assoc]

theorem leave_next [Fintype J] [DecidableEq J]
    (B : ℕ → Matrix J I ℕ) (C : Matrix J J ℕ) (n : ℕ) :
    leave B C (n+1) = C * leave B C n + B (n+1) := by
  unfold leave
  rw [reflect,reflect,sum_range_succ,Nat.sub_self,pow_zero,Matrix.one_mul,Matrix.mul_sum]
  refine congrArg (· + B (n+1)) (sum_congr rfl (fun i hi => ?_))
  rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega,
    pow_succ',Matrix.mul_assoc]

end WilliamsSSE.Paper.Cuts.FiniteChart
end
