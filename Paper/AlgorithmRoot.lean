import Paper.AlgorithmPower

/-! # A tail-recursive dyadic loop using the division-free determinant -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegerAlgorithm
open Matrix Finset
open _root_.WilliamsSSE.Paper.PerronTest _root_.WilliamsSSE.Paper.Orbit
open _root_.WilliamsSSE.Paper.IntegralDet (tabulate tabulate_eq matrix matrix_eq)
open Williams.PositiveDelay (ints)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {d k e m n t a b c h D : ℕ} {A : Matrix I I ℕ} {y : I → ℤ}

def greater (A : Matrix I I ℕ) (u h : ℕ) : Bool :=
  let M := matrix (integerPencil A u h)
  let d := IntegralDet.eval M
  decide (d ≠ 0 ∧ ∀ i, 0 ≤ d * IntegralDet.eval (M.updateCol i (fun _ => 1)))

theorem greater_eq (A : Matrix I I ℕ) (u h : ℕ) : greater A u h = above A u h := by
  simp only [greater,above,matrix_eq,IntegralDet.eval_eq]

def advance (A : Matrix I I ℕ) (D : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let v := 2*p.1
  let h := 2*p.2
  (if greater A (v+D) h then v else v+D,h)

def loop (A : Matrix I I ℕ) (D : ℕ) (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | n+1 => loop A D (advance A D p) n

theorem loop_eq (A : Matrix I I ℕ) (D k n : ℕ) :
    loop A D (bisect A D k,2^k) n = (bisect A D (k+n),2^(k+n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have g : advance A D (bisect A D k,2^k) = (bisect A D (k+1),2^(k+1)) := by
      simp only [advance,greater_eq,bisect,pow_succ']
    rw [loop,g,ih,show k+1+n=k+(n+1) by omega]

def root (A : Matrix I I ℕ) (D k : ℕ) := (loop A D (0,1) k).1

theorem root_eq (A : Matrix I I ℕ) (D k : ℕ) : root A D k = bisect A D k := by
  simpa [root,bisect] using congrArg Prod.fst (loop_eq A D 0 k)

end WilliamsSSE.Paper.IntegerAlgorithm
