import Paper.PlaceRoots

/-! # Characters of the entire signed centralizer from residual eigenlines -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}
variable [Fact l.Prime] {a : ZMod l}

variable {v : Fin n → ZMod l}

def actionOnLine (c : Simple A a)
    (e : Module.End.HasEigenvector (reduce l (ints A)).toLin' a v) :
    group A false →* ZMod l where
  toFun x := (scalar c e x).choose
  map_one' := by
    apply smul_left_injective (ZMod l) e.2
    dsimp only
    rw [← (scalar c e 1).choose_spec,matrix_one,map_one,one_mulVec,one_smul]
  map_mul' x y := by
    apply smul_left_injective (ZMod l) e.2
    dsimp only
    rw [← (scalar c e (x*y)).choose_spec,matrix_mul,map_mul,← mulVec_mulVec]
    conv_lhs => rw [(scalar c e y).choose_spec,mulVec_smul,(scalar c e x).choose_spec]
    rw [mul_smul,smul_comm]

def eigenUnit (c : Simple A a) : group A false →* (ZMod l)ˣ :=
  (actionOnLine c (eigenvector c).choose_spec).toHomUnits

theorem line_action (c : Simple A a) (x : group A false)
    (e : Module.End.HasEigenvector (reduce l (ints A)).toLin' a v) :
    reduce l (matrix x) *ᵥ v = (eigenUnit c x).val • v := by
  let w := (eigenvector c).choose
  have t : reduce l (matrix x) *ᵥ w = (eigenUnit c x).val • w :=
    (scalar c (eigenvector c).choose_spec x).choose_spec
  have r : v ∈ Module.End.eigenspace (reduce l (ints A)).toLin' a := e.1
  rw [← eigenline c (eigenvector c).choose_spec,Submodule.mem_span_singleton] at r
  obtain ⟨z,rfl⟩ := r
  change reduce l (matrix x) *ᵥ (z • w) = _
  rw [mulVec_smul,t,smul_comm]

variable [Fact p.Prime]

def rootTest (s : p ∣ l-1) (c : Simple A a) :
    group A false →* Multiplicative (ZMod p) := (read s).comp (eigenUnit c)

theorem rootTest_eq (s : p ∣ l-1) (c : Simple A a) (x : group A false) :
    rootTest s c x = 1 ↔ ∃ y : (ZMod l)ˣ, y^p=eigenUnit c x :=
  read_zero s _

end WilliamsSSE.Paper.Central.Criteria
end
