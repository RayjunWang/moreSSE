import Paper.CentralChar
import Paper.PlaceCriterion

/-! # The rational polynomial used in the general bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
open Criteria
variable {n : ℕ} {A : Mat n n} {g : Fin n → ℤ}

theorem Cyclic.poly_eq (c : Cyclic A g) (s : 0 < n) :
    poly A = (polynomial g).map (algebraMap ℤ ℚ) := by
  rw [← c.char s]
  exact Matrix.charpoly_map (ints A) (Int.castRingHom ℚ)

theorem Cyclic.root_iff (c : Cyclic A g) (s : 0 < n) (x : ℝ) :
    x ∈ realRoots A ↔ Relation g x := by
  have b := c.poly_eq s
  have t : poly A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [realRoots,Multiset.mem_toFinset,mem_aroots,and_iff_right t,b,eval_poly]

scoped instance quintic : Fact (Irreducible (poly Model5.A)) :=
  ⟨by rw [Model5.cyclic.poly_eq (by decide)]; exact Model5.irreducible⟩

scoped instance septic : Fact (Irreducible (poly Model7.A)) :=
  ⟨by rw [Model7.cyclic.poly_eq (by decide)]; exact Model7.irreducible⟩

theorem rising {a b : ℝ} (f : ℝ → ℝ) (c : Continuous f)
    (t : a < b) (u : f a < 0) (w : 0 < f b) : ∃ x, a < x ∧ x < b ∧ f x = 0 := by
  obtain ⟨x,⟨r,s⟩,e⟩ := intermediate_value_Icc t.le c.continuousOn
    (show 0 ∈ Set.Icc (f a) (f b) from ⟨u.le,w.le⟩)
  refine ⟨x,r.lt_of_ne ?_,s.lt_of_ne ?_,e⟩
  · rintro rfl; exact u.ne e
  · rintro rfl; exact w.ne e.symm

theorem Model5.real :
    ∃ x : ℝ, 1 < x ∧ realRoots Model5.A = {x} := by
  obtain ⟨x,a,_,c⟩ := rising (a:=1) (b:=3) (fun t => t^5-(1+3*t^2+t^4))
    (by fun_prop) (by norm_num) (by norm_num) (by norm_num)
  have r := (Model5.relation x).mpr (sub_eq_zero.mp c)
  refine ⟨x,a,?_⟩
  ext y
  rw [Model5.cyclic.root_iff (by decide),Finset.mem_singleton]
  exact ⟨fun h => le_antisymm (Model5.ordered r h) (Model5.ordered h r),fun h => h.symm ▸ r⟩

end WilliamsSSE.Paper.Central
end
