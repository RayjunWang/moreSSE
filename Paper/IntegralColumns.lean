import SSE

/-! # Integer row additions that leave the finished columns fixed -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.IntegralReduction
open Matrix Williams

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B : Matrix I I ℤ} {S : Finset I} {a i j : I}

/-- Columns outside S have already been turned into columns of the identity. -/
def Fixed (S : Finset I) (A : Matrix I I ℤ) : Prop :=
  ∀ j ∉ S, ∀ i, A i j = (1 : Matrix I I ℤ) i j

/-- A remaining matrix on which it suffices to prove the word assertion. -/
structure Step (S : Finset I) (A B : Matrix I I ℤ) : Prop where
  det : B.det = 1
  fixed : Fixed S B
  back : Depth.Word 1 B → Depth.Word 1 A

theorem initial (d : A.det = 1) (f : Fixed S A) : Step S A A :=
  ⟨d, f, id⟩

theorem shear (ij : i ≠ j) (t : ℤ) : Depth.Word 1 (transvection i j t) := by
  simpa only [transvection, one_mul] using Depth.Word.step i j ij (s := (1:ℤ)) t

/-- Row i may change, including when i indexes a finished column. It is
the source j that must index an unfinished column. -/
theorem Step.add (h : Step S A B) (ij : i ≠ j) (s : j ∈ S) (t : ℤ) :
    Step S A (transvection i j t * B) := by
  constructor
  · rw [det_mul, det_transvection_of_ne _ _ ij, h.det, one_mul]
  · intro k hk r
    by_cases e : r = i
    · subst r
      have m : j ≠ k := fun q => hk (q ▸ s)
      rw [transvection_mul_apply_same, h.fixed k hk j, one_apply_ne m,
        mul_zero, add_zero, h.fixed k hk i]
    · rw [transvection_mul_apply_of_ne _ _ _ _ e, h.fixed k hk r]
  · intro w
    have p := Depth.Word.join (shear ij (-t)) w
    rw [← mul_assoc, transvection_mul_transvection_same _ _ ij, neg_add_cancel,
      transvection_zero, one_mul] at p
    exact h.back p

theorem Step.off (h : Step S A B) (ha : a ∈ S) (hj : j ∉ S) :
    B.adjugate a j = 0 := by
  have e : B.adjugate * B = 1 := by rw [adjugate_mul, h.det, one_smul]
  have q : a ≠ j := fun c => hj (c ▸ ha)
  calc
    _ = (B.adjugate * (1 : Matrix I I ℤ)) a j := by rw [mul_one]
    _ = (B.adjugate * B) a j := by
      simp only [Matrix.mul_apply, h.fixed j hj]
    _ = _ := by rw [e, one_apply_ne q]

theorem Step.primitive (h : Step S A B) (ha : a ∈ S)
    {p : ℤ} (div : ∀ i ∈ S, p ∣ B i a) : p ∣ 1 := by
  have e : B.adjugate * B = 1 := by rw [adjugate_mul, h.det, one_smul]
  have u : (B.adjugate * B) a a = 1 := by rw [e, one_apply_eq]
  rw [← u, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro i _
  by_cases t : i ∈ S
  · exact dvd_mul_of_dvd_right (div i t) _
  · rw [h.off ha t, zero_mul]
    exact dvd_zero _

theorem Step.nonzero (h : Step S A B) (ha : a ∈ S) :
    ∃ i ∈ S, B i a ≠ 0 := by
  by_contra! k
  have bad := h.primitive ha (p := 0) (fun i hi => by rw [k i hi])
  simp at bad

end WilliamsSSE.Paper.IntegralReduction
