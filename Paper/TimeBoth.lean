import Paper.TimeTraced

/-! # The same image steps read forward and in transpose reverse order -/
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

def Both (h : 0<N) (F : Pivot.Z m₀ m₀) (G : Pivot.Z n₀ n₀) (U : Pivot.Z m₀ n₀)
    (v z : SG.Vector N) := Traced h F G U v ∧ Traced h Gᵀ Fᵀ Uᵀ z

theorem Both.nil (F : Pivot.Z m₀ m₀) : Both h F F 1 0 0 :=
  ⟨.nil _,by rw [transpose_one];exact .nil _⟩

theorem Both.step {R : Pivot.Z m₀ n₀} {S : Pivot.Z n₀ m₀}
    (e : F=R*S) (g : G=S*R) :
    Both h F G R (Paper.Scan.total h R S) (Paper.Scan.total h Rᵀ Sᵀ) := by
  refine ⟨.step e g,.step ?_ ?_⟩
  · rw [g,transpose_mul]
  rw [e,transpose_mul]

theorem Both.join {v' z' : SG.Vector N} (a : Both h F G U v z) (b : Both h G H V v' z') :
    Both h F H (U*V) (v+v') (z+z') := by
  refine ⟨a.1.join b.1,?_⟩
  rw [transpose_mul,add_comm]
  exact b.2.join a.2

def bill (h : 0<N) (F : Pivot.Z m₀ m₀) (C D : Frame m₀) (op : Bool) : SG.Vector N :=
  if op then Paper.Scan.total h (rise C D)ᵀ (fall F C D)ᵀ
  else Paper.Scan.total h (rise C D) (fall F C D)

theorem advance {C D : Frame m₀} {A : Pivot.Z C.rank C.rank}
    (p : Layer F U i C.mat) (q : Layer F U (i+1) D.mat)
    (e : F*U=U*G) (u : C.mat*A=F*C.mat) (w : Both h F A C.mat v z) :
    ∃ B, D.mat*B=F*D.mat ∧ Both h F B D.mat (v+bill h F C D false) (z+bill h F C D true) := by
  have f := rise_ok (C:=C) (D:=D) p q
  have g := fall_ok (C:=C) (D:=D) p q e
  have t : A=rise C D*fall F C D :=
    ImageBasis.cancel p.independent (by rw [u,← Matrix.mul_assoc,f,g])
  have r := w.join (Both.step t rfl)
  rw [f] at r
  exact ⟨_,by rw [← Matrix.mul_assoc,g,Matrix.mul_assoc,f],r⟩

end Stair

end WilliamsSSE.Paper.Fast
end
