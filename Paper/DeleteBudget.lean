import Paper.DeleteQuery

/-! # The complete reduction respects the primitive query budget -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Prescription
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
    {g : I → ℕ} {h : J → ℕ} {l k p m n : ℕ} {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable {a b c d r s : ℕ} {t : I}

variable {f z : Test}

theorem Agree.remove (e : Agree d (queryHeight d a) (queryWidth d a r) f z)
    (q : Stage A B X d a r k) (n : ℕ) :
    Prescription.remove f n A B X = Prescription.remove z n A B X := by
  induction n generalizing k I J with
  | zero => rfl
  | succ n ih =>
    rw [Prescription.remove,Prescription.remove]
    by_cases h : (transient (ints A)).Nonempty
    · simp only [h]
      exact ih (q.first_step ((transient (ints A)).min'_mem h))
    · simp only [h]
      by_cases g : (transient (ints B)).Nonempty
      · simp only [g]
        exact ih (q.last_step ((transient (ints B)).min'_mem g))
      · simp only [g]
        have b := q.budget
        obtain ⟨s,t,w⟩ := q.sizes
        exact Agree.classes (a:=height d a) (r:=total d a r d) e ⟨by omega,s,t,w⟩

theorem whole {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
    {R : Matrix (Fin m) (Fin n) ℤ}
    (x : ∀ i j, A i j ≤ 2^a) (y : ∀ i j, B i j ≤ 2^a) (u : Width R r)
    (e : Agree (m+n) (queryHeight (m+n) a) (queryWidth (m+n) a (PosLag.frontBits n a r)) f z) :
    verify f A B R = verify z A B R := by
  have c : Width (trimmed B R) (PosLag.frontBits n a r) :=
    PosLag.front_small (cast_width y) u
  have s := start x y c (show Fintype.card (Fin m) + Fintype.card (Fin n) ≤ m+n by simp)
  have v : IntegralDet.matrix (R * IntegerAlgorithm.zpow (ints B) n) = trimmed B R := by
    rw [IntegralDet.matrix_eq,IntegerAlgorithm.zpow_eq,trimmed,Fintype.card_fin]
  unfold verify
  rw [v,Agree.remove (a:=a) (r:=PosLag.frontBits n a r) e s (m+n)]

end WilliamsSSE.Paper.Prescription
