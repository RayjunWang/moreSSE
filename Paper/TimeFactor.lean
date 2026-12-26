import Paper.TimeFrame

/-! # Exact transition matrices computed with a selected scaled inverse -/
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

def solve (C : Pivot.Z m₀ k) (D : Pivot.Z m₀ r) :=
  let w := Pivot.selectedInverse C
  divideBy (w.1 * D) w.2

theorem solve_ok (h : Function.Injective C.mulVec) (e : ∃ U, C*U=D) :
    C*solve C D=D := by
  obtain ⟨V,f⟩ := e
  let w := Pivot.selectedInverse C
  have a : w.2 ≠ 0 := (Pivot.selected _).1
  have b : C*w.1*C=w.2 • C := Pivot.local_inverse (Pivot.selected C).1 (Pivot.selected C).2
  have g : w.1*C=w.2 • (1 : Pivot.Z k k) :=
    ImageBasis.cancel h (by rw [← Matrix.mul_assoc,b,Matrix.mul_smul,Matrix.mul_one])
  have t : V=solve C D := ImageBasis.coordinate_value a g f
  rw [← t,f]

def rise (C : Frame m₀) (D : Frame m₀) := solve C.mat D.mat
def fall (F : Pivot.Z m₀ m₀) (C D : Frame m₀) := solve D.mat (F*C.mat)

theorem rise_ok {C D : Frame m₀} (a : Layer F U i C.mat) (b : Layer F U (i+1) D.mat) :
    C.mat*rise C D=D.mat := solve_ok a.independent (a.inclusion b)

theorem fall_ok {C D : Frame m₀} (a : Layer F U i C.mat) (b : Layer F U (i+1) D.mat)
    (e : F*U=U*G) : D.mat*fall F C D=F*C.mat :=
  solve_ok b.independent (a.move b e)

end Stair

end WilliamsSSE.Paper.Fast
end
