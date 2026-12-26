import Paper.TimeFactor
import Paper.TimeRouteClass

/-! # Keeping the integral product and both path evaluations together -/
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

def Traced (h : 0<N) (F : Pivot.Z m₀ m₀) (G : Pivot.Z n₀ n₀)
    (U : Pivot.Z m₀ n₀) (v : SG.Vector N) :=
  ∃ w, Runs F G w ∧ Chain (SG.rule N) F G U (fees N w) ∧ raw h w = v

theorem Traced.nil (F : Pivot.Z m₀ m₀) : Traced h F F 1 0 :=
  ⟨[],.empty F,.nil F,rfl⟩

theorem Traced.step {R : Pivot.Z m₀ n₀} {S : Pivot.Z n₀ m₀}
    (e : F=R*S) (g : G=S*R) : Traced h F G R (Paper.Scan.total h R S) := by
  subst F G
  refine ⟨[⟨m₀,n₀,R,S,false⟩],.fwd R S (.empty _),?_,?_⟩
  · simpa [fees,Letter.fee] using
      (Chain.step (s:=SG.rule N) (P:=R) (Q:=S) rfl rfl)
  simp [raw,Letter.pivotCost]

theorem append_runs {u w : List Letter} (a : Runs F G u) (b : Runs G H w) :
    Runs F H (u++w) := by
  induction a with
  | empty => exact b
  | fwd R S _ ih => exact .fwd R S (ih b)
  | bwd R S _ ih => exact .bwd R S (ih b)

theorem Traced.join (a : Traced h F G U v) (b : Traced h G H V z) :
    Traced h F H (U*V) (v+z) := by
  obtain ⟨u,p,q,rfl⟩ := a
  obtain ⟨w,e,f,rfl⟩ := b
  refine ⟨u++w,append_runs p e,?_,?_⟩
  · simpa [fees] using q.join f
  simp [raw]

theorem Traced.cost {A : Mat m₀ m₀} {B : Mat n₀ n₀}
    (p : Traced h (ints A) (ints B) U v) :
    ∃ z : SG.Vector N, Chain (SG.rule N) (ints A) (ints B) U z ∧
      Transport.endpoint h A - Transport.endpoint h B + v - z ∈ SG.group A N := by
  obtain ⟨w,a,b,rfl⟩ := p
  exact ⟨_,b,by simpa only [price,dif_pos h] using Route.price_mod a N⟩

end Stair

end WilliamsSSE.Paper.Fast
end
