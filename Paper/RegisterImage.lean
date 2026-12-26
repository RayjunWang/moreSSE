import Paper.RegisterAppend

/-! # Identifying the generated lattice in the original coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Minors Stairs
variable {r l k : ℕ} {T U B R : Board r}

def arrange (r : ℕ) : Stairs.Index r ≃ Fin (r+(r+r)) :=
  ((Equiv.refl (Fin r)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def scalarIndex (r : ℕ) (i : Fin r) : Fin (r+(r+r)) := Fin.natAdd r (Fin.natAdd r i)

def parts (T U : Board r) (i : ℕ) :=
  joinCols U (joinCols (T^i) (((↑((T^i).det.natAbs):ℤ) • (1:Board r))))

theorem arranged (i : ℕ) (j : Fin r) (k : Stairs.Index r) :
    parts T U i j (arrange r k)=enlarged T U i j k := by
  rcases k with a|a|a
  · exact join_left .. 
  · exact (join_right ..).trans (join_left ..)
  · exact (join_right ..).trans (join_right ..)

theorem relabel (i : ℕ) (v : Fin (r+(r+r)) → ℤ) :
    parts T U i *ᵥ v = enlarged T U i *ᵥ (v ∘ arrange r) := by
  ext j
  change (∑ k, parts T U i j k * v k) = ∑ k, enlarged T U i j k * v (arrange r k)
  exact ((arrange r).sum_comp (fun k => parts T U i j k * v k)).symm.trans
    (Finset.sum_congr rfl fun k _ => congrArg (· * v (arrange r k)) (arranged ..))

theorem parts_iff (i : ℕ) (x : V r) : generated (parts T U i) x ↔ lattice T U i x := by
  rw [← enlarged_iff]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(relabel _ _).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨v ∘ (arrange r).symm,?_⟩
    rw [relabel,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]

theorem parts_scalar (i : ℕ) : HasScalar (parts T U i) (scalarIndex r) (T.det.natAbs^i) :=
  fun a b => (arranged _ a (.inr (.inr b))).trans (Stairs.scalar _ _ _ a b)

def baseAt (T U : Board r) (i : ℕ) :=
  triangularValue (parts T U i) (scalarIndex r) (T.det.natAbs^i)

theorem baseAt_frame (i : ℕ) (h : T.det ≠ 0) : frame T U i (baseAt T U i) := by
  have w := basis_value _ _ _ (parts_scalar (T:=T) (U:=U) i)
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr h))
  exact ⟨w.1,fun x => (parts_iff _ _).symm.trans (w.2 _)⟩

end WilliamsSSE.Paper.Machine
end
