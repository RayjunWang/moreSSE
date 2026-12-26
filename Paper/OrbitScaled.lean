import Paper.OrbitRatio

/-! # Clearing a common denominator in determinants -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable {A B : ℕ} {q t : ℂ}
variable [DecidableEq J] {Z : Matrix J J ℂ}

theorem det_scaled (p : ∀ i j, Rep x (q * Z i j) m) :
    Rep x (q^(Fintype.card J) * Z.det) (detCost (Fintype.card I) (Fintype.card J) m) := by
  rw [← Matrix.det_smul]
  exact Rep.det p

theorem adj_scaled (p : ∀ i j, Rep x (q * Z i j) m) (u : Rep x q m) (i j : J) :
    Rep x (q^(Fintype.card J) * Z.adjugate i j) (detCost (Fintype.card I) (Fintype.card J) m) := by
  rw [Matrix.adjugate_apply]
  apply det_scaled
  intro a b
  by_cases h : a = j
  · subst a
    rw [updateRow_self]
    by_cases f : b = i
    · subst b
      simpa using u
    rw [Pi.single_eq_of_ne f,mul_zero]
    exact Rep.zero _ _
  rw [updateRow_ne h]
  exact p a b

theorem det_small (p : ∀ i j, Rep x (q * Z i j) m) (u : Rep x q m)
    (a : Fintype.card J ≤ n) (b : 1 ≤ Fintype.card I*m)
    (q' : q ≠ 0) (s : x ≠ 0) (t : Z.det ≠ 0) :
    1 ≤ size (Fintype.card I) (detCost (Fintype.card I) n m) * ‖Z.det‖ :=
  ((u.pow (Fintype.card J)).up (detCost_uniform a b)).quotient_low
    ((det_scaled p).up (detCost_mono a b)) (mul_ne_zero (pow_ne_zero _ q') t) s

theorem adj_size (p : ∀ i j, Rep x (q * Z i j) m) (u : Rep x q m)
    (a : Fintype.card J ≤ n) (b : 1 ≤ Fintype.card I*m)
    (q' : q ≠ 0) (s : x ≠ 0) (i j : J) :
    ‖Z.adjugate i j‖ ≤ size (Fintype.card I) (detCost (Fintype.card I) n m) :=
  ((u.pow (Fintype.card J)).up (detCost_uniform a b)).quotient
    ((adj_scaled p u i j).up (detCost_mono a b)) (pow_ne_zero _ q') s

end WilliamsSSE.Paper.Orbit
end
