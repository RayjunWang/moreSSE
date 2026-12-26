import Paper.TimeBoth

/-! # A sum of independent local evaluations along a prescribed ladder -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Finset Williams.PositiveDelay
open ImageBasis (Layer)
namespace Stair
variable {m₀ n₀ k l N d r i : ℕ} {F : Pivot.Z m₀ m₀} {G : Pivot.Z n₀ n₀}
  {U : Pivot.Z m₀ n₀} {C : Pivot.Z m₀ k} {D : Pivot.Z m₀ r}
open Williams
open WilliamsSSE.Signed (Mat Chain)
open Route (Runs Letter fees raw price)
variable {h : 0<N} {H : Pivot.Z k k} {V : Pivot.Z n₀ k} {v z : SG.Vector N}

def charges (h : 0<N) (F : Pivot.Z m₀ m₀) (U : Pivot.Z m₀ n₀) (l : ℕ) (T : Frame m₀)
    (op : Bool) (i : ℕ) : SG.Vector N :=
  ∑ j ∈ range i, bill h F (between F U l T j) (between F U l T (j+1)) op

theorem climb {T : Frame m₀} (h : 0<N) (t : Layer F U l T.mat) (e : F*U=U*G) (i : ℕ) :
    let B := between F U l T i
    ∃ A, B.mat*A=F*B.mat ∧ Both h F A B.mat
      (charges h F U l T false i) (charges h F U l T true i) := by
  induction i with
  | zero =>
    simp only [charges,range_zero,Finset.sum_empty]
    exact ⟨F,(Matrix.one_mul _).trans (Matrix.mul_one _).symm,.nil _⟩
  | succ i ih =>
    obtain ⟨A,a,b⟩ := ih
    simp only [charges,sum_range_succ]
    exact advance (C:=between F U l T i) (D:=between F U l T (i+1))
      (between_ok t i) (between_ok t (i+1)) e a b

theorem climb_last {T : Frame m₀} (h : 0<N) (t : Layer F U l T.mat) (e : F*U=U*G)
    (p : 0<l) :
    ∃ A, T.mat*A=F*T.mat ∧ Both h F A T.mat
      (charges h F U l T false l) (charges h F U l T true l) := by
  have r : between F U l T l = T := by simp [between,p.ne']
  have a := climb (T:=T) h t e l
  dsimp only at a
  rw [r] at a
  exact a

end Stair

end WilliamsSSE.Paper.Fast
end
