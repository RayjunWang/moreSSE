import Paper.OrbitFinite

/-! # Heights of determinants, adjugates and Cramer numerators -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
variable [DecidableEq J] {Z : Matrix J J ℂ}

def detCost (d k m : ℕ) := k.factorial*(d*m)^k

theorem Rep.det (p : ∀ i j, Rep x (Z i j) m) :
    Rep x Z.det (detCost (Fintype.card I) (Fintype.card J) m) := by
  rw [Matrix.det_apply,detCost,← Fintype.card_perm]
  apply Rep.sum
  intro σ
  apply Rep.units
  rw [← card_univ]
  exact Rep.product (fun i => p (σ i) i) _

theorem Rep.adj (p : ∀ i j, Rep x (Z i j) m) (w : 1 ≤ m) (i j : J) :
    Rep x (Z.adjugate i j) (detCost (Fintype.card I) (Fintype.card J) m) := by
  rw [Matrix.adjugate_apply]
  apply Rep.det
  intro a b
  by_cases h : a = j
  · subst a
    rw [updateRow_self]
    by_cases q : b = i
    · subst b
      simpa using (Rep.one x).up w
    rw [Pi.single_eq_of_ne q]
    exact Rep.zero _ _
  rw [updateRow_ne h]
  exact p a b

theorem Rep.cramer (p : ∀ i j, Rep x (Z i j) m) (q : ∀ i, Rep x (u i) m) (i : J) :
    Rep x (Z.cramer u i) (detCost (Fintype.card I) (Fintype.card J) m) := by
  rw [Matrix.cramer_apply]
  apply Rep.det
  intro a b
  by_cases h : b = i
  · subst b
    rw [updateCol_self]
    exact q a
  rw [updateCol_ne h]
  exact p a b

end WilliamsSSE.Paper.Orbit
end
