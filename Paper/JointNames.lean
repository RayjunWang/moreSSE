import Paper.JointMark

/-! # Changing the finite set of names for a marked presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

omit [DecidableEq I] [DecidableEq K] in
theorem compare_names {I' : Type} [Fintype I'] {H' : Matrix I K ℕ}
    {L T : Type} [Fintype L] [Fintype T] [DecidableEq L]
    (e : L ≃ J) (f : T ≃ K) (i : I' ≃ I) :
    Realizes (B.submatrix e e) (C.submatrix f f) (V.submatrix e i * H'.submatrix i f)
      ↔ Realizes B C (V*H') := by
  rw [Matrix.submatrix_mul_equiv]
  exact ⟨Realizes.undo e f,fun w => w.change e f⟩

def rename (x : Mark A) (e : K ≃ I) (f : J ≃ x.target) : Mark (A.submatrix e e) :=
  tagged (Corners.rec_change x.live f) (Corners.lag_change x.lag e f)

theorem rename_test (x y : Mark A) (e : K ≃ I) {L : Type} [Fintype L] [DecidableEq L]
    (f : J ≃ x.target) (u : L ≃ y.target) :
    Same (rename x e f) (rename y e u) ↔ Same x y :=
  compare_names f u e

theorem enough [Finite E] (pay : Mark A → E)
    (test : ∀ x y, Same x y ↔ pay x = pay y)
    (p : E → Mark A) (injects : ∀ i j, Same (p i) (p j) → i = j) :
    Function.Surjective pay := by
  have h : Function.Injective (pay ∘ p) :=
    fun {i j} e => injects i j ((test _ _).mpr e)
  exact Function.Surjective.of_comp (Finite.surjective_of_injective h)

def moved (x : Mark A) (e : J ≃ I) : Mark (A.submatrix e e) :=
  rename x e (Equiv.refl _)

def Classifier.move [Finite E] (e : J ≃ I) (q : Classifier (A.submatrix e e) E) : Classifier A E := by
  let pay := fun x => q.pay (moved x e)
  have t (x y) : Same x y ↔ pay x = pay y :=
    (rename_test x y e (Equiv.refl _) (Equiv.refl _)).symm.trans (q.test _ _)
  refine ⟨pay,t,?_⟩
  choose p hp using q.onto
  let u := fun i => moved (p i) e.symm
  have r (i j) (v : Same (u i) (u j)) : i = j :=
    (hp i).symm.trans (((q.test _ _).mp ((rename_test (p i) (p j) e.symm (.refl _) (.refl _)).mp v)).trans (hp j))
  suffices h : ∀ {B : Matrix I I ℕ} (p : E → Mark B), B = A →
      (∀ i j, Same (p i) (p j) → i = j) → Function.Surjective pay from
    h u (by simp [Matrix.submatrix_submatrix]) r
  intro B z eq
  subst B
  intro a
  exact enough pay t z a

end WilliamsSSE.Paper.Joint
end
