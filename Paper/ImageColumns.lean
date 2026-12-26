import Paper.FormsBounds
import Paper.DeleteWidth
import Paper.SmallInverse

/-! # Discrete columns inside their rational span -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

def rat {I : Type} (x : I → ℤ) : I → ℚ := fun i => (x i:ℚ)

theorem rat_inj {I : Type} : Function.Injective (rat (I:=I)) := by
  intro x y e
  funext i
  exact Int.cast_injective (congrFun e i)

omit [DecidableEq J] in
theorem rat_mul (M : Matrix (Fin m) J ℤ) (x : J → ℤ) :
    rat (M *ᵥ x) = ∑ j, (x j:ℚ) • rat (M.col j) := by
  ext i
  simp [rat,mulVec,dotProduct,Finset.sum_apply,mul_comm]

def space (M : Matrix (Fin m) J ℤ) := Submodule.span ℚ (Set.range fun j => rat (M.col j))

def generator (M : Matrix (Fin m) J ℤ) (j : J) : space M :=
  ⟨rat (M.col j),Submodule.subset_span ⟨j,rfl⟩⟩

def lattice (M : Matrix (Fin m) J ℤ) : AddSubgroup (space M) where
  carrier := {v | ∃ x, rat (M *ᵥ x) = v.val}
  zero_mem' := ⟨0,by simp;rfl⟩
  add_mem' := by
    rintro v w ⟨x,e⟩ ⟨y,f⟩
    refine ⟨x+y,?_⟩
    rw [mulVec_add,Submodule.coe_add,← e,← f]
    ext i
    simp [rat]
  neg_mem' := by
    rintro v ⟨x,e⟩
    refine ⟨-x,?_⟩
    rw [mulVec_neg,Submodule.coe_neg,← e]
    ext i
    simp [rat]

theorem generator_mem (M : Matrix (Fin m) J ℤ) (j : J) : generator M j ∈ lattice M :=
  ⟨Pi.single j 1,by rw [mulVec_single_one];rfl⟩

omit [DecidableEq J] in
theorem sum_member (M : Matrix (Fin m) J ℤ) (x : J → ℤ) : rat (M *ᵥ x) ∈ space M := by
  rw [rat_mul]
  exact (space M).sum_mem (fun i _ => (space M).smul_mem _ (generator M i).property)

omit [Fintype J] [DecidableEq J] in
theorem full {P : Submodule ℚ (space M)} (e : ∀ j, generator M j ∈ P) : P = ⊤ := by
  have h : space M ≤ P.map (space M).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨generator M j,e j,rfl⟩
  apply top_unique
  intro v _
  obtain ⟨x,hx,u⟩ := h v.property
  exact (show x = v from Subtype.ext u) ▸ hx

end WilliamsSSE.Paper.ImageBasis
end
