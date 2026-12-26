import Paper.LocalityRoots

/-! # Every pair of opposite diagonal corrections is realizable -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}
variable {F G : Matrix I I (Jet (N+1))} {x : Jet (N+1)}

theorem reduce_unit (i j : I) (z : ℤ) :
    (red N).mapMatrix (cm (1 + Matrix.single i j z)) =
      1 + Matrix.single i j (z : Jet (N+1)) := by
  rw [cm_add,show cm (1:Block I) = 1 from Matrix.map_one _ (map_zero _) (map_one _),
    map_add,map_one]
  refine congrArg (1 + ·) ?_
  change ((Matrix.single i j z).map Polynomial.C).map (red N) = _
  rw [Matrix.map_single, Matrix.map_single]
  simp

theorem diagonal_pair (i j : I) (a : Van x) :
    Available (Matrix.single i i x + Matrix.single j j (-x)) := by
  by_cases t : i=j
  · subst j
    rw [← Matrix.single_neg,add_neg_cancel]
    exact .zero
  let C : Block I := 1 + Matrix.single j i 1
  let D : Block I := 1 + Matrix.single j i (-1)
  have u : StableWord (cm C) := by
    intro e
    unfold C
    rw [cm_add,show cm (1:Block I) = 1 from Matrix.map_one _ (map_zero _) (map_one _),
      cm,Matrix.map_single]
    exact ⟨_,.elementary _ (Ne.symm t) _⟩
  have nil : Matrix.single j i (1:ℤ) * Matrix.single j i 1 = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ t _
  have l : C*D=1 := by
    simp only [C,D,← Matrix.single_neg,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_neg,nil]
    abel
  have r : D*C=1 := by
    simp only [C,D,← Matrix.single_neg,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
      Matrix.mul_one,Matrix.neg_mul,nil]
    abel
  have p := ((rotated l r u t a).add (off t a.neg)).add (off (Ne.symm t) a)
  unfold C D at p
  rw [reduce_unit,reduce_unit,Int.cast_neg,Int.cast_one,← Matrix.single_neg,
    ← Matrix.single_neg] at p
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,
    Matrix.single_mul_single_same,one_mul,mul_one] at p
  rw [← Matrix.single_neg]
  convert p using 1
  abel

end WilliamsSSE.Paper.Locality
end
