import Paper.ObstructionLaws

/-! # Reduction of the signed class and the periodic subgroup -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Obstruction
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}

variable (h : 0 < N) (k : 0 < K) (le : N ≤ K)

def reduce : Kernel k →+ Kernel h :=
  (read h).toAddMonoidHom.comp ((SG.project le).comp (read k).symm.toAddMonoidHom)

theorem reduce_read (x : SG.Vector K) :
    reduce h k le (read k x) = read h (SG.project le x) := by
  change read h (SG.project le ((read k).symm (read k x))) = _
  rw [AddEquiv.symm_apply_apply]

open Williams.Restriction.Stable Williams.Restriction.Truncation

theorem reduce_val (z : Kernel k) :
    push (downgrade le) z.toMul.val = (reduce h k le z).toMul.val := by
  obtain ⟨v,rfl⟩ := (read k).surjective z
  rw [reduce_read]
  exact Layers.truncate h k le v

theorem reduce_image (A : Mat m m) :
    (periodic k A).map (reduce h k le) = periodic h A := by
  rw [periodic,periodic,AddSubgroup.map_map,← SG.image A le,AddSubgroup.map_map]
  congr 1
  exact AddMonoidHom.ext (reduce_read h k le)

theorem maps (A : Mat m m) :
    periodic k A ≤ (periodic h A).comap (reduce h k le) :=
  AddSubgroup.map_le_iff_le_comap.mp (reduce_image h k le A).le

def descend (A : Mat m m) : Values k A →+ Values h A :=
  QuotientAddGroup.map _ _ _ (maps h k le A)

theorem cut_vector (le : N ≤ K) (r : StationaryIso e) :
    SG.project le (vector K r) = vector N r := by
  apply vector_unique _ (vector_spec N r)
  obtain ⟨X,a,u,q,w,t⟩ := vector_spec K r
  refine ⟨X,a,SG.project le u,q,?_,?_⟩
  · rw [← SG.restrict_rule le]
    exact Characters.push_chain _ w
  rw [t,map_sub,map_nsmul]
  unfold timeValue
  rw [SG.natural_projection le]

theorem descend_class (r : StationaryIso e) :
    descend h k le A (omegaClass k r) = omegaClass h r := by
  rw [omegaClass,descend,QuotientAddGroup.map_mk,reduce_read,map_neg,cut_vector le r]
  rfl

end WilliamsSSE.Paper.Obstruction
end
