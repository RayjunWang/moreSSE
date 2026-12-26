import Paper.CollarScale

/-! # One projection per level, in order from the bottom up -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}

def gate (H : ℕ) (F : Block I) (s : ℤ → Prop) [DecidablePred s] : Grid H I :=
  Matrix.diagonal fun i => if s i.val then F else 1

theorem rises (s : ℤ → Prop) [DecidablePred s] (a : ∀ i, s i → i ≤ y) (π : Projection F) :
    Rises N (grade π N y) (flat H I (gate H F s)) := by
  rintro ⟨r,i⟩ ⟨l,j⟩ h
  change gate H F s r l i j ≠ 0 at h
  by_cases e : r=l
  · subst l
    change (_ ∧ gate H F s r r i j=1) ∨ _
    rw [gate,diagonal_apply_eq] at h ⊢
    split at h
    next c =>
      rw [if_pos c]
      rcases π.support i j h with ⟨d,b⟩|⟨t,u⟩
      · exact .inl ⟨by rw [d],b⟩
      right
      simp [grade,height,t,u,a _ c]
    next c =>
      rw [if_neg c]
      have d : i=j := by by_contra d;simp [d] at h
      left
      subst j
      exact ⟨rfl,Matrix.one_apply_eq _⟩
  simp [gate,e] at h

theorem keeps (a : z < 0) :
    Keeps (core H I) (flat H I (gate H F (· = z))) := by
  rintro ⟨r,i⟩ h ⟨l,j⟩
  change r.val=0 at h
  change gate H F (· = z) l r j i = _
  by_cases e : l=r
  · subst l
    simp [gate,Matrix.one_apply,h,a.ne']
  simp [gate,e]

theorem walk_mul {J : Type} [Fintype J] {A B : Matrix J J ℤ} {h : J → ℤ}
    (a : Walk h A) (b : Rises N h B) : Walk h (A*B) := by
  intro i j p
  by_contra! e
  apply p
  apply Finset.sum_eq_zero
  intro l _
  change A i l * B l j=0
  by_cases w : A i l=0
  · rw [w,zero_mul]
  have v := a i l w
  by_cases t : B l j=0
  · rw [t,mul_zero]
  rcases b l j t with ⟨rfl,_⟩|u <;> omega


end WilliamsSSE.Paper.Collar
end
