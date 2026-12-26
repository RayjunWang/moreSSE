import Paper.PlaceSign

/-! # The retraction on prime quotients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n p d : ℕ} {A : Mat n n}
variable [ir : Fact (Irreducible (poly A))] [NeZero n]

def splitOrder (p : ℕ) (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    Powers (group A false) p →ₗ[ZMod p] Powers (group A true) p :=
  linear ((project (group A true) p).comp (adjust h a))

theorem split_onto (p : ℕ) (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    Function.Surjective (splitOrder p h a) := by
  intro x
  obtain ⟨y,u⟩ := project_onto (Multiplicative.ofAdd x)
  refine ⟨(project _ p (includeOrder A y)).toAdd,?_⟩
  rw [splitOrder,linear_apply,MonoidHom.comp_apply,retract,u]
  rfl

theorem split_kernel (p : ℕ) (h : PrimitiveGraph A) (a : IsUnit (ints A)) :
    (splitOrder p h a).ker = Submodule.span (ZMod p)
      {(project (group A false) p (negative A)).toAdd} := by
  apply le_antisymm
  · intro x b
    obtain ⟨y,u⟩ := project_onto (Multiplicative.ofAdd x)
    have t : (project _ p y).toAdd = x := congrArg Multiplicative.toAdd u
    rw [LinearMap.mem_ker,← t,splitOrder,linear_apply,MonoidHom.comp_apply] at b
    have e : project _ p (adjust h a y) = 1 := Multiplicative.toAdd.injective b
    have j : project _ p (includeOrder A (adjust h a y)) = 1 := by
      obtain ⟨z,i⟩ := (project_eq _).mp e
      exact (project_eq _).mpr ⟨includeOrder A z,by rw [← map_pow,i]⟩
    rw [← t]
    rcases dichotomy h a y with f|f
    · rw [f,j]
      exact Submodule.zero_mem _
    · rw [f,map_mul,j,mul_one]
      exact Submodule.subset_span (Set.mem_singleton _)
  · rw [Submodule.span_le]
    rintro x (rfl : x = _)
    apply LinearMap.mem_ker.mpr
    rw [splitOrder,linear_apply,MonoidHom.comp_apply,adjust_neg,map_one]
    rfl

end WilliamsSSE.Paper.Central.Criteria
end
