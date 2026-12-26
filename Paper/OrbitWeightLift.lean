import Paper.OrbitWeightSystem
import Paper.OrbitDeterminant

/-! # Clearing the normalized Perron weights by a single determinant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {P : Matrix I I ℝ} {w x y : I → ℝ} {r : ℝ} {m n q k : ℕ}
variable {u : J → ℂ}

theorem Rep.real_det (p : ∀ i j, Rep u (P i j) m) :
    Rep u (P.det : ℂ) (detCost (Fintype.card J) (Fintype.card I) m) := by
  change Rep u (Complex.ofRealHom P.det) _
  rw [RingHom.map_det]
  exact Rep.det p

omit [Fintype I] in
theorem system_bound (t : Rep u (r:ℂ) m) (g : ∀ i j, Rep u (P i j) m) (i j : I) :
    Rep u (system P r i j) (m+m+1) := by
  rw [system,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    transpose_apply,of_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
  apply Rep.add _ (Rep.one _)
  apply Rep.sub _ (g j i)
  by_cases e : i = j
  · subst j
    simpa using t
  simp only [Matrix.one_apply_ne e,mul_zero,Complex.ofReal_zero]
  exact Rep.zero _ _

theorem system_cramer (p : Weight P w r) (i : I) :
    (system P r).det * w i = ((system P r).updateCol i (fun _ => 1)).det := by
  rw [← Matrix.cramer_apply,← system_weight p,cramer_eq_adjugate_mulVec,
    mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul]

def rowCost (d m : ℕ) := detCost d d (m+m+1)

theorem weight_lift [Nonempty I] {u : I → ℂ}
    (p : Weight P w r) (h : ∀ i, 0 < x i) (e : P *ᵥ x = r • x)
    (s : ∀ i j, 0 < (P^q) i j) (t : Rep u (r:ℂ) m) (g : ∀ i j, Rep u (P i j) m) :
    ∃ z : ℂ, z ≠ 0 ∧ Rep u z (rowCost (Fintype.card I) m) ∧
      ∀ i, Rep u (z*w i) (rowCost (Fintype.card I) m) := by
  have d := ((isUnit_iff_isUnit_det _).mp (system_unit p h e s)).ne_zero
  refine ⟨(system P r).det,by exact_mod_cast d,Rep.real_det (system_bound t g),?_⟩
  intro i
  rw [← Complex.ofReal_mul,system_cramer p]
  apply Rep.real_det
  intro j k
  by_cases v : k = i
  · subst k
    rw [updateCol_self,Complex.ofReal_one]
    exact (Rep.one _).up (by omega)
  rw [updateCol_ne v]
  exact system_bound t g _ _

end WilliamsSSE.Paper.Orbit
end
