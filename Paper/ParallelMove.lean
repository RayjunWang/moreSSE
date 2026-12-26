import Paper.LocalityPivots

/-! # Forcing a single successor while preserving multiplicities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ}
  {x y : I} {k n p : ℕ}

/-- Only vertices with an entrance from a row distinct from x are kept. -/
def Keep (A : Matrix I I ℕ) (x y : I) := ∃ i, i ≠ x ∧ A i y ≠ 0

abbrev Space (A : Matrix I I ℕ) (x : I) := Option {y : I // Keep A x y}

/-- Substitute the outgoing row of x for a fresh coordinate. -/
def take (A : Matrix I I ℕ) (x : I) : Matrix I (Space A x) ℕ := Matrix.of fun i j =>
  match j with
  | none => if i=x then 1 else 0
  | some u => if i=x then 0 else A i u.val

def send (A : Matrix I I ℕ) (x : I) : Matrix (Space A x) I ℕ := Matrix.of fun i j =>
  match i with
  | none => A x j
  | some u => if j=u.val then 1 else 0

def next (A : Matrix I I ℕ) (x : I) := send A x * take A x

theorem product (A : Matrix I I ℕ) (x : I) : take A x * send A x = A := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_option]
  by_cases e : i=x
  · simp [take,send,e]
  by_cases t : A i j=0
  · have f (u : {y // Keep A x y}) :
        take A x i (some u) * send A x (some u) j = 0 := by
      by_cases h : j=u.val
      · simp [take,send,← h,t]
      simp [send,h]
    simp only [f,Finset.sum_const_zero]
    simp [take,e,t]
  let u : {y // Keep A x y} := ⟨j,i,e,t⟩
  rw [Finset.sum_eq_single u]
  · simp [u,take,send,e]
  · intro v _ ne
    have f : j ≠ v.val := fun b => ne (Subtype.ext b.symm)
    simp [send,f]
  simp

theorem full (h : Marker.Full A) (x : I) : Marker.Full (next A x) := by
  have s (i : Space A x) : ∃ j, send A x i j ≠ 0 := by
    cases i with
    | none => exact h.live x
    | some i => exact ⟨i.val, by simp [send]⟩
  have t (j : Space A x) : ∃ i, take A x i j ≠ 0 := by
    cases j with
    | none => exact ⟨x,by simp [take]⟩
    | some j =>
      obtain ⟨i,f,g⟩ := j.property
      exact ⟨i,by simp [take,f,g]⟩
  obtain ⟨p,_,a⟩ := h
  refine ⟨p+1,by omega,fun i j => ?_⟩
  rw [next,raised,product]
  obtain ⟨v,hv⟩ := s i
  obtain ⟨w,hw⟩ := t j
  exact (a v w).trans (sandwich hv hw _)

end WilliamsSSE.Paper.Parallel
end
