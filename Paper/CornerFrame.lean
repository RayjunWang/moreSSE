import Paper.CornerPrecision
import Paper.FramePositive
import Paper.CornerQuantitative

/-! # Reading rational frames in the quotient algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s m k ℓ N r : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {u v : (Local.Mat n)ˣ}

abbrev vertex (o : Basis (Fin s) ℚ E) (b : Basis (Fin n) ℚ (part e)) :=
  Local.uniform (model o b)

theorem recover_frame (a : Data Λ o e b) (d : Data Λ o f c)
    (p : Frames.Acts (vertex o c) (vertex o b) u) :
    ∃ q : Fraction e f, q.matrix b c = (u:Local.Mat n) ∧ q.flip.matrix c b = (↑u⁻¹:Local.Mat n) := by
  have l (i : Option (Fin s)) :
      Forms.rational n (model o c i) * (u:Local.Mat n) =
        (u:Local.Mat n) * Forms.rational n (model o b i) := by
    cases i with
    | none => exact p 0
    | some i => exact p i.succ
  have w (i : Option (Fin s)) :
      Forms.rational n (model o b i) * (↑u⁻¹:Local.Mat n) =
        (↑u⁻¹:Local.Mat n) * Forms.rational n (model o c i) := by
    cases i with
    | none => exact p.inv 0
    | some i => exact p.inv i.succ
  obtain ⟨x,i,t⟩ := recover a d l
  obtain ⟨y,j,h⟩ := recover d a w
  have q := Units.inv_mul u
  have r := Units.mul_inv u
  rw [← t,← h,multiply,identify b a.fixed] at q
  rw [← t,← h,multiply,identify c d.fixed] at r
  exact ⟨⟨x,y,i,j,q,r,⟨0,Subring.mem_top _⟩,⟨0,Subring.mem_top _⟩⟩,t,h⟩

def readFrame (a : e*e=e) (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f))
    (P : Local.Mat n) := (Matrix.toLin b c P (base a)).val

theorem read_array (a : e*e=e) (p : Arrow e f x) : readFrame a b c (array b c p)=x := by
  rw [readFrame,array,Matrix.toLin_toMatrix]
  exact p.src

theorem read_pair (a : e*e=e) (q : Fraction e f) (t : q.matrix b c=(u:Local.Mat n)) :
    readFrame a b c (u:Local.Mat n)=q.forward := by rw [← t];exact read_array a q.src

end WilliamsSSE.Paper.Corner
end
