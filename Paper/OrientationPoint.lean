import Paper.OrientationSign

/-! # A single nonzero positive element determines the sign -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orientation
open Williams Williams.Components Williams.PositiveDelay WilliamsSSE.Bridge
open Matrix Polynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {a b k l m n q : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M] {g : I → M} {f : J → M} {x : M}

def Point (g : I → M) (x : M) : Prop :=
  ∃ (n : ℕ) (R : Matrix I Unit ℕ), (X:Z)^n • Marks.cols g (cm (ints R)) = fun _ => x

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem name (g : I → M) (i : I) : Point g (g i) := by
  classical
  refine ⟨0,Matrix.of fun k _ => if k = i then 1 else 0,?_⟩
  ext j
  simp [Marks.cols,Marks.ev,Matrix.col,cm,ite_smul,apply_ite C]

variable {U : Matrix I J ℤ}
omit [DecidableEq I] [DecidableEq J] in
theorem transfer (e : (X:Z)^l • Marks.cols g (cm U) = f) (b : Point f x) :
    ∃ (d : ℕ) (R : Matrix J Unit ℕ),
      (X:Z)^d • Marks.cols g (cm (U * ints R)) = fun _ => x := by
  obtain ⟨n,R,r⟩ := b
  exact ⟨n+l,R,by rw [cm_mul,cols_mul,pow_add,mul_smul,← cols_scaled,e,r]⟩

omit [DecidableEq I] [DecidableEq J] in
theorem transport {W : Matrix I J ℕ}
    (e : (X:Z)^l • Marks.cols g (cm (ints W)) = f) (b : Point f x) : Point g x := by
  obtain ⟨d,R,r⟩ := transfer e b
  exact ⟨d,W*R,by rwa [ints_mul]⟩

omit [DecidableEq J] in
theorem not_negative (s : Model (turn (ints A)) g) (ne : x ≠ 0)
    (a : Point g x) (b : Point f x) (e : (X:Z)^l • Marks.cols g (cm U) = f) :
    ¬ Plus (ints A) (-U) := by
  obtain ⟨n,W,v⟩ := a
  obtain ⟨d,R,r⟩ := transfer e b
  obtain ⟨i,j,_,h⟩ := s.agreement (v.trans r.symm)
  rintro ⟨t,ht⟩
  have z : Good (ints A ^ (i+t) * ints W) := ((good_ints A).pow _).mul (good_ints W)
  have q : Good (-(ints A ^ (i+t) * ints W)) := by
    rw [add_comm,pow_add,Matrix.mul_assoc,h,← Matrix.mul_assoc,← pow_add,
      add_comm,pow_add,Matrix.mul_assoc,← Matrix.mul_assoc (ints A^t),← Matrix.mul_neg,
      ← Matrix.neg_mul,← Matrix.mul_neg]
    exact ((good_ints A).pow _).mul (ht.good.mul (good_ints R))
  have w : ints A ^ (i+t) * ints W = 0 := by
    ext a b
    have p := q a b
    rw [Matrix.neg_apply] at p
    exact le_antisymm (by rw [Matrix.zero_apply];omega) (z a b)
  have y := (s.later (ints W) n (i+t)).trans v
  rw [w] at y
  apply ne
  simpa [Marks.cols,Marks.ev,cm] using (congrFun y ()).symm

end WilliamsSSE.Paper.Orientation
end
