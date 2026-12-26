import Paper.DeliveryUnconditional

/-! # Coordinates in the basis of an embedded matrix algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Matrix Module Williams.PositiveDelay WilliamsSSE.Filtered
variable {D J : Type} [Ring D] [Algebra ℚ D] [Fintype J] [DecidableEq J]
  {s k d : ℕ} {ι : D →ₗ[ℚ] Matrix J J ℚ} {o : Basis (Fin s) ℚ D}
  {W : Fin s → Matrix J J ℤ}

def stacked (W : Fin s → Matrix J J ℤ) :=
  Matrix.of fun ij : J × J => fun i => W i ij.1 ij.2

def assemble (o : Basis (Fin s) ℚ D) (P : Matrix (Fin s) Unit ℤ) :=
  ∑ i, (P i ():ℚ) • o i

theorem stacked_mul (v : ∀ i, up (W i)=(d:ℚ) • ι (o i))
    (P : Matrix (Fin s) Unit ℤ) (i j : J) :
    ((stacked W * P) (i,j) ():ℚ) = (d:ℚ) * ι (assemble o P) i j := by
  simp only [mul_apply,stacked,of_apply,Int.cast_sum,Int.cast_mul,assemble,map_sum,map_smul,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change up (W k) i j * _ = _
  rw [v,Matrix.smul_apply,smul_eq_mul]
  ring

theorem stacked_unique (h : Function.Injective ι) (p : 0<d)
    (v : ∀ i, up (W i)=(d:ℚ) • ι (o i))
    (P Q : Matrix (Fin s) Unit ℤ) (a : stacked W*P=stacked W*Q) : P=Q := by
  have e : assemble o P=assemble o Q := by
    apply h
    ext i j
    apply mul_left_cancel₀ (show (d:ℚ)≠0 by positivity)
    rw [← stacked_mul v,← stacked_mul v,a]
  ext i j
  cases j
  have r := congrArg (o.coord i) e
  simp [assemble,Basis.coord_apply,Finsupp.single_apply] at r
  exact r

theorem stacked_solution {Λ : Subring D} {z : D} {C : Matrix J J ℤ}
    (v : ∀ i, up (W i)=(d:ℚ) • ι (o i)) (a : up C=(d:ℚ) • ι z)
    (p : Forms.Integral Λ.toAddSubgroup o) (q : z ∈ Λ) :
    stacked W * Matrix.of (fun i (_ : Unit) => ⌊o.repr z i⌋) =
      Matrix.of (fun ij : J × J => fun _ : Unit => C ij.1 ij.2) := by
  have b : assemble o (Matrix.of (fun i (_ : Unit) => ⌊o.repr z i⌋)) = z := by
    refine Eq.trans ?_ (o.sum_repr z)
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨w,h⟩ := p.2 _ q i
    rw [of_apply,h,Int.floor_intCast]
  ext ⟨i,j⟩ u
  cases u
  apply Int.cast_injective (α:=ℚ)
  rw [stacked_mul v,b]
  exact (congrArg (fun M => M i j) a).symm

end WilliamsSSE.Paper.Machine
end
