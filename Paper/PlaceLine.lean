import Paper.PlaceCriterion
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # The invariant line of a simple root in a residue field -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [Fact l.Prime] {a : ZMod l}

def reduce (l : ℕ) : ZMat n →+* Matrix (Fin n) (Fin n) (ZMod l) :=
  (Int.castRingHom (ZMod l)).mapMatrix

def Simple (A : Mat n n) (a : ZMod l) :=
  (reduce l (ints A)).charpoly.rootMultiplicity a = 1

theorem eigenvector (c : Simple A a) :
    ∃ v, Module.End.HasEigenvector (reduce l (ints A)).toLin' a v := by
  apply Module.End.HasEigenvalue.exists_hasEigenvector
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin']
  unfold Simple at c
  exact (rootMultiplicity_pos'.mp (lt_of_lt_of_eq Nat.zero_lt_one c.symm)).2

variable {v : Fin n → ZMod l}

theorem eigenline (c : Simple A a) (e : Module.End.HasEigenvector (reduce l (ints A)).toLin' a v) :
    Submodule.span (ZMod l) {v} = Module.End.eigenspace (reduce l (ints A)).toLin' a := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr e.1)) ?_
  rw [finrank_span_singleton (K:=ZMod l) e.2]
  unfold Simple at c
  have w := LinearMap.finrank_eigenspace_le (reduce l (ints A)).toLin' a
  rwa [Matrix.charpoly_toLin',c] at w

theorem scalar (c : Simple A a) (e : Module.End.HasEigenvector (reduce l (ints A)).toLin' a v)
    (x : group A false) :
    ∃ t : ZMod l, reduce l (matrix x) *ᵥ v = t • v := by
  have u : reduce l (matrix x) *ᵥ v ∈ Module.End.eigenspace (reduce l (ints A)).toLin' a := by
    rw [Module.End.mem_eigenspace_iff]
    change reduce l (ints A) *ᵥ (reduce l (matrix x) *ᵥ v) = _
    have k : reduce l (ints A) *ᵥ v = a • v := e.apply_eq_smul
    rw [mulVec_mulVec,((comm x).map (reduce l)).eq,← mulVec_mulVec,k,mulVec_smul]
  rw [← eigenline c e,Submodule.mem_span_singleton] at u
  exact u.imp fun _ b => b.symm

end WilliamsSSE.Paper.Central.Criteria
end
