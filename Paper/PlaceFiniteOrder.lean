import Paper.PlaceProjection

/-! # Finite order in the ordered centralizer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}

theorem eventual_add (a : Later A M) (b : Later A N) : Later A (M+N) := by
  obtain ⟨k,B,x⟩ := a
  obtain ⟨l,C,y⟩ := b
  refine ⟨k+l,B*A^l+C*A^k,?_⟩
  have e : N*ints A^(k+l)=ints C*ints A^k := by
    rw [Nat.add_comm k l,pow_add,← mul_assoc,y]
  rw [add_mul,e,pow_add,← mul_assoc,x,← ints_pow,← ints_pow,← ints_mul,← ints_mul]
  ext i j; simp

theorem matrix_pow {b : Bool} (x : group A b) (m : ℕ) :
    matrix (x^m) = matrix x ^ m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,matrix_one]
  | succ m ih => rw [pow_succ,pow_succ,matrix_mul,ih]

theorem later_sum (x : group A true) (m : ℕ) :
    Later A (∑ i ∈ Finset.range m, (matrix x)^(i+1)) := by
  induction m with
  | zero => exact ⟨0,0,by ext; simp⟩
  | succ m ih =>
    rw [Finset.sum_range_succ,← matrix_pow]
    exact eventual_add ih ((x^(m+1)).property.2 rfl).1

theorem sum_ne [NeZero n] (a : IsUnit (ints A)) (x : group A true) (b : 0 < m) :
    (∑ i ∈ Finset.range m, matrix x ^ i) ≠ 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  intro z
  rw [Finset.sum_range_succ',pow_zero] at z
  have w := later_sum x m
  rw [eq_neg_of_add_eq_zero_left z] at w
  exact minus_forbidden a w

variable [ir : Fact (Irreducible (poly A))] [NeZero n]

theorem torsion_free (a : IsUnit (ints A)) (x : group A true)
    (w : IsOfFinOrder x) : x = 1 := by
  obtain ⟨m,b,e⟩ := w.exists_pow_eq_one
  let z := (embedding A true x).val.val
  have t : z^m=1 := by
    have p := congrArg (embedding A true) e
    rw [map_pow,map_one] at p
    exact congrArg (fun y : (𝓞 (FieldOf A))ˣ => y.val.val) p
  have g : (∑ i ∈ Finset.range m, z^i) ≠ 0 := by
    intro u
    apply sum_ne a x b
    apply rat_inj
    have s := congrArg (action A) u
    simp only [z,map_sum,map_pow,value_spec,map_zero] at s ⊢
    exact s
  have j : z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
    ((geom_sum_mul z m).trans (sub_eq_zero.mpr t))).resolve_left g)
  apply matrix_inj
  apply rat_inj
  rw [matrix_one,map_one,← value_spec]
  exact (congrArg (action A) j).trans (map_one _)

end WilliamsSSE.Paper.Central.Criteria
end
