import Paper.RegisterImage

/-! # Fixing the endpoint bases of the signed word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Minors Stairs
variable {r l k : ℕ} {T U B R : Board r}

def ladder (T U : Board r) (l i : ℕ) : Board r :=
  if i=0 then 1 else if i=l then U else baseAt T U i

theorem ladder_frame (u : T.det≠0) (v : U*R=T^l) (i : ℕ) :
    frame T U i (ladder T U l i) := by
  unfold ladder
  split
  next h => subst i;exact initial ..
  next _ =>
    split
    next h => subst i;exact final u v
    next _ => exact baseAt_frame i u

theorem ladder_word {G : Type} [AddCommGroup G]
    (s : Williams.StationaryTriangles.MatrixRule G)
    (u : T.det≠0) (p : T*U=U*B) (v : U*R=T^l) (d : 0<l) :
    WilliamsSSE.Signed.Chain s T B U (bill s T (ladder T U l) l) := by
  have w := Stairs.word p _ (by simp [ladder]) (ladder_frame u v) s l
  have y := ladder_frame u v l
  have a : ladder T U l l = U := by rw [ladder,if_neg d.ne',if_pos rfl]
  rw [a] at w y
  have b : action T U = B := by unfold action;rw [p,divide_mul y.1]
  rwa [b] at w

end WilliamsSSE.Paper.Machine
end
