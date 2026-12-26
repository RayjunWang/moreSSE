import Paper.StripFactor

/-! # Isolation of boundary indices during a replacement -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} {f : Layered D} {c : ℕ}

namespace Patch
variable {T : Type} [Fintype T] (p : f.Patch d c T)

variable (e : Fin r → I) (h : ∀ i, Core (f.tag (e i)))

def keep (d : ℕ) (T : Type) (e : Fin r → I) (h : ∀ i, Core (f.tag (e i))) :
    Fin r → f.Space d T :=
  fun i => .inl ⟨e i,fun z => z.1 (h i)⟩

theorem retained : inc (keep d T e h) * p.carry = inc e := by
  rw [inc_mul]
  rfl

theorem retained' : p.carry * (inc e)ᵀ = (inc (keep d T e h))ᵀ := by
  rw [mul_inc]
  ext j i
  cases j with
  | inl u =>
    simp [carry,inc,keep,Subtype.ext_iff,eq_comm]
  | inr t =>
    have x : p.coeff t (e i) = 0 :=
      Nat.eq_zero_of_not_pos fun z => (p.matched z).1.1 (h i)
    simp [carry,inc,keep,x]

theorem at_boundary (q : AtLevel D.level a e) (b : a = 0 ∨ a = k) :
    AtLevel (D.level ∘ p.old) a (keep d T e h) := by
  refine ⟨?_,fun i => q.here i,?_⟩
  · intro i j eq
    exact q.inj (congrArg p.old eq)
  · rintro (u|t) z
    · obtain ⟨i,a⟩ := q.onto u.val z
      exact ⟨i,congrArg Sum.inl (Subtype.ext a)⟩
    have x : D.level (p.index t).val = a := z
    have y := f.inside (p.index t).property
    omega

def term (X : Mat r r) (e : Fin r → I) (h : ∀ i, Core (f.tag (e i))) (d : ℕ) (T : Type) :=
  (inc e)ᵀ * X * (inc (keep d T e h))

omit [Fintype T] in
theorem term_on (X : Mat r r) (i : I) (u : f.Outside d) :
    term X e h d T i (.inl u) = supported e X i u.val := by
  simp [term,supported,Matrix.mul_apply,inc,keep,Subtype.ext_iff]

omit [Fintype T] in
theorem term_off (X : Mat r r) (i : I) (t : T) :
    term X e h d T i (.inr t) = 0 := by
  simp [term,Matrix.mul_apply,inc,keep]

theorem carry_term (X : Mat r r) :
    p.carry * term X e h d T = supported (keep d T e h) X := by
  rw [term,← Matrix.mul_assoc,← Matrix.mul_assoc,p.retained' e h]
  rfl

end Patch

end Layered

end WilliamsSSE.Paper.Strip
end
