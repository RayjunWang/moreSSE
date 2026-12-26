import Paper.ObstructionDrop

/-! # The induced map is an isomorphism when the removed orbit length occurs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Obstruction
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}

variable (h : 0 < N) (k : 0 < K) (le : N ≤ K)

theorem project_onto (le : N ≤ K) : Function.Surjective (SG.project le) := by
  intro v
  refine ⟨fun i => if b : i.val < N then v ⟨i.val,b⟩ else 0,?_⟩
  funext i
  exact dif_pos i.isLt

theorem descend_onto (A : Mat m m) :
    Function.Surjective (descend h k le A) := by
  intro x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v,rfl⟩ := (read h).surjective u
  obtain ⟨w,rfl⟩ := project_onto le v
  refine ⟨QuotientAddGroup.mk (read k w),?_⟩
  rw [descend,QuotientAddGroup.map_mk,reduce_read]

theorem lift_iff (x : SG.Vector K) (avail : ∀ d : ℕ, ∀ [NeZero d],
    N < d → d ≤ K → 0 < count d A) :
    SG.project le x ∈ SG.group A N ↔ x ∈ SG.group A K := by
  constructor
  · intro hx
    rw [← SG.image A le] at hx
    obtain ⟨w,p,q⟩ := hx
    have z : x - w ∈ SG.group A K := by
      rw [← SG.resolve (x-w)]
      refine AddSubgroup.sum_mem _ fun i _ => ?_
      by_cases u : i.val < N
      · have a := congrFun q ⟨i.val,u⟩
        change w i = x i at a
        rw [Pi.sub_apply,a,sub_self]
        rw [map_zero]
        exact AddSubgroup.zero_mem _
      exact SG.phase_mem A i (avail _ (by omega) i.isLt) _
    simpa using (SG.group A K).add_mem z p
  intro hx
  rw [← SG.image A le]
  exact ⟨_,hx,rfl⟩

theorem iso (avail : ∀ d : ℕ, ∀ [NeZero d], N < d → d ≤ K → 0 < count d A) :
    Function.Bijective (descend h k le A) := by
  refine ⟨?_,descend_onto h k le A⟩
  intro x y e
  have q : descend h k le A (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  obtain ⟨u,t⟩ := QuotientAddGroup.mk_surjective (x-y)
  obtain ⟨v,rfl⟩ := (read k).surjective u
  rw [← t,descend,QuotientAddGroup.map_mk,reduce_read,QuotientAddGroup.eq_zero_iff,
    read_mem,lift_iff le v avail] at q
  rw [← t,QuotientAddGroup.eq_zero_iff,read_mem]
  exact q

end WilliamsSSE.Paper.Obstruction
end
