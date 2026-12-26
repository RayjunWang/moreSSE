import Paper.OrientationPoint

/-! # Positive rectangles at a finite time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orientation
open Williams Williams.Components Williams.PositiveDelay WilliamsSSE.Bridge
open Matrix Polynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {a b k l m n q : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M] {g : I → M} {f : J → M} {x : M}

theorem rect (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (s : Model (turn (ints A)) g) (t : Model (turn (ints B)) f)
    (ne : x ≠ 0) (a : Point g x) (b : Point f x) :
    ∃ (U : Matrix I J ℕ) (k : ℕ), A*U = U*B ∧ (X:Z)^k • Marks.cols g (cm (ints U)) = f := by
  obtain ⟨l,k,U,V,e,p,q,w⟩ := s.integer_pair t
  obtain ⟨n,h⟩ := (polarity ha hb e p q).resolve_right (not_negative s ne a b w)
  refine ⟨natural (ints A^n * U),l+n,ints_inj ?_,?_⟩
  · rw [ints_mul,ints_mul,ints_nat h.good,← Matrix.mul_assoc,← pow_succ',pow_succ,
      Matrix.mul_assoc,e,Matrix.mul_assoc]
  rw [ints_nat h.good,s.later,w]

theorem lift_pair {W : Matrix I J ℕ} {Y : Matrix J I ℕ}
    (s : Model (turn (ints A)) g) (t : Model (turn (ints B)) f)
    (x₁ : A*W = W*B) (x₂ : B*Y = Y*A)
    (p : (X:Z)^a • Marks.cols g (cm (ints W)) = f)
    (q : (X:Z)^b • Marks.cols f (cm (ints Y)) = g) :
    ∃ (l d : ℕ) (U : Matrix I J ℕ), Lag A B U Y l ∧
      (X:Z)^d • Marks.cols g (cm (ints U)) = f := by
  obtain ⟨i,v⟩ := s.returns p q
  obtain ⟨j,w⟩ := t.returns q p
  have l : A^i*(W*Y) = A^(i+(b+a)) :=
    ints_inj (by rw [ints_mul,ints_mul,ints_pow,ints_pow,v])
  have r : B^j*(Y*W) = B^(j+(a+b)) :=
    ints_inj (by rw [ints_mul,ints_mul,ints_pow,ints_pow,w])
  refine ⟨i+j+(b+a),a+(i+j),A^(i+j)*W,⟨?_,x₂,?_,?_⟩,?_⟩
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,x₁,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,add_comm i j,pow_add,Matrix.mul_assoc,l,← pow_add,add_assoc]
  · rw [← Matrix.mul_assoc,← Components.commute x₂,Matrix.mul_assoc,pow_add,
      Matrix.mul_assoc,r,← pow_add,add_comm b a,add_assoc]
  rw [ints_mul,ints_pow,s.later,p]

end WilliamsSSE.Paper.Orientation
end
