import Paper.TimeClimb
import Paper.ImageEnd

/-! # Correctness of the two finite sums for a specified intertwiner -/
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

def dual (T : Frame m₀) (U : Pivot.Z m₀ n₀) : Frame n₀ :=
  ⟨T.rank,(solve T.mat U)ᵀ⟩

def totalCharges (h : 0<N) (F : Pivot.Z m₀ m₀) (G : Pivot.Z n₀ n₀)
    (U : Pivot.Z m₀ n₀) (l : ℕ) : SG.Vector N :=
  let T := middle F U l
  let D := dual T U
  charges h F U l T false l + charges h Gᵀ D.mat l D true l

theorem literal (h : 0<N) {Y : Pivot.Z n₀ m₀}
    (e : F*U=U*G) (f : U*Y=F^l) (g : Y*U=G^l) (p : 0<l) :
    Traced h F G U (totalCharges h F G U l) := by
  let T := middle F U l
  let D := dual T U
  let E := solve T.mat U
  have t : Layer F U l T.mat := middle_ok _ _ _
  have r : T.mat*E=U := solve_ok t.independent t.factor
  obtain ⟨A,a,b⟩ := climb_last (T:=T) h t e p
  obtain ⟨S,s⟩ := ImageBasis.quotient t f r
  have q := ImageBasis.dual_time t a e r
  have u := ImageBasis.dual_layer s (show Y*T.mat*E=G^l by rw [Matrix.mul_assoc,r,g])
  obtain ⟨B,c,d⟩ := climb_last (T:=D) h u q p
  have k : B = Aᵀ := ImageBasis.cancel u.independent (c.trans q)
  rw [k] at d
  have y : Traced h A G E (charges h Gᵀ D.mat l D true l) := d.2
  have j := b.1.join y
  rw [r] at j
  exact j

end Stair

end WilliamsSSE.Paper.Fast
end
