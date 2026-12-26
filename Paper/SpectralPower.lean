import Paper.SpectralBlockAction

/-! # Clearing a delayed inverse on a signed stationary presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}
variable {A B U V : Matrix I I ℤ}

theorem start (A : Matrix I I ℤ) : Elementary.layer (turn A) 0=1 := by
  change Elementary.aug.mapMatrix (turn A) = 1
  rw [Bridge.turn,map_sub,map_one,sub_eq_self]
  ext i j
  simp [Elementary.aug]

def tail (A : Matrix I I ℤ) (l : ℕ) :=
  -(∑ i ∈ Finset.range l, ((X:Z) • cm A)^i)

theorem commute (h : A*U=U*A) : cm U * turn A = turn A * cm U := by
  rw [Bridge.turn,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,← cm_mul,← cm_mul,h]

theorem delayed (t : V*U=A^l) :
    tail A l * turn A = ((X:Z)^l • cm V) * cm U - 1 := by
  rw [tail,Bridge.turn,Matrix.neg_mul,geom_sum_mul_neg,neg_sub,Matrix.smul_mul,← cm_mul,
    t,cm_pow,smul_pow]

theorem model_after (h : A*U=U*A) (t : V*U=A^l) (x : Model (turn A) a) :
    Model (turn A) (Marks.cols a (cm U)) := by
  obtain ⟨φ,w⟩ := x.map (x.cross h)
  have f : φ ∘ a = Marks.cols a (cm U) := funext w
  have b := blocks (commute h) (delayed t) (turn_det A) (start A) x f.symm
  have s := (b.source (padded x)).restrict (fun y => ⟨y,Matrix.one_mulVec _⟩)
  rw [← f]
  exact s

theorem subst_constant (c : ℕ) (U : Matrix I I ℤ) :
    (substY c).mapMatrix (cm U) = cm U := by
  apply Matrix.ext
  intro i j
  simp [cm]

theorem subst_turn (c : ℕ) (A : Matrix I I ℤ) :
    (substY c).mapMatrix (turn A) = turn ((c:ℤ) • A) := by
  rw [Bridge.turn,map_sub,map_one,Bridge.turn]
  congr 1
  apply Matrix.ext
  intro i j
  change substY c (X * Polynomial.C (A i j)) = (X:Z) * Polynomial.C ((c:ℤ) * A i j)
  simp [subst_X,y,mul_assoc]

theorem scale_inverse (c : ℕ) (h : A*U=U*A) (t : V*U=A^l)
    (q : Model (turn ((c:ℤ) • A)) a) :
    Model (turn ((c:ℤ) • A)) (Marks.cols a (cm U)) := by
  apply model_after (V:=((c:ℤ)^l) • V) (l:=l) _ _ q
  · rw [Matrix.smul_mul,Matrix.mul_smul,h]
  rw [Matrix.smul_mul,t,smul_pow]

end WilliamsSSE.Paper.Spectral
end
