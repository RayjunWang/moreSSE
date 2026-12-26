import Paper.ObstructionGroup

/-! # Composition and alignment of the signed class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Obstruction
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}

theorem change (h : 0 < N) (r : StationaryIso e) (p : Plan.Match N A B)
    (q : Plan.Match N B B) :
    delta h r (fun i => (p i).comp (q i)) = delta h r p + read h ((SG.plan N).value q) := by
  unfold delta
  erw [Plan.value_comp (SG.plan N) p q,← map_add]
  congr 1
  abel

theorem compose (h : 0 < N) (r : StationaryIso e) (s : StationaryIso f)
    (p : Plan.Match N A B) (q : Plan.Match N B C) :
    delta h (r.join s) (fun i => (p i).comp (q i)) = delta h r p + delta h s q := by
  unfold delta
  erw [Plan.value_comp (SG.plan N) p q,vector_comp N r s,← map_add]
  congr 1
  abel

theorem add (h : 0 < N) (r : StationaryIso e) (s : StationaryIso f) :
    omegaClass h (r.join s) = omegaClass h r +
      QuotientAddGroup.mk (read h (-vector N s)) := by
  rw [omegaClass,vector_comp N r s,neg_add,map_add,QuotientAddGroup.mk_add,omegaClass]

theorem trivial (h : 0 < N) (r : StationaryIso e) :
    omegaClass h r = 0 ↔ vector N r ∈ SG.group A N := by
  rw [omegaClass,QuotientAddGroup.eq_zero_iff,read_mem,AddSubgroup.neg_mem_iff]

theorem exact (h : 0 < N) (r : StationaryIso e) (p : Plan.Match N A B) :
    delta h r p = 0 ↔ vector N r = (SG.plan N).value p := by
  rw [delta,← (read h).map_zero,(read h).injective.eq_iff,sub_eq_zero,eq_comm]

/-- Theorem 1.2 at every admissible stopping level. -/
theorem mixing (h : 0 < N) (a : PrimitiveGraph A) (b : PrimitiveGraph B)
    (t : SG.Tail A N) (r : Ordered e) :
    (∀ d : ℕ, ∀ [NeZero d], count d A = count d B) ∧
    (WordAction e ↔ omegaClass h (e:=e) r.1 = 0) ∧
    ∀ p : Plan.Match N A B, Induces e p ↔ delta h (e:=e) r.1 p = 0 := by
  have q : StationaryIso e := r.1
  exact ⟨q.periods,(signed_criterion a b t r).trans (trivial h q).symm,
    fun p => (mixing_named a b t r p).trans (exact h q p).symm⟩

/-- Size-only choice of an admissible level for any primitive system
other than the singleton fixed point. -/
def stop (m : ℕ) := 32 * Growth.horizon m * Growth.horizon m

theorem stops (a : PrimitiveGraph A) (nontriv : ¬(m = 1 ∧ A = 1)) :
    2 ≤ stop m ∧ SG.Tail A (stop m) := by
  have : Nonempty (Fin m) := a.1
  have hh := Growth.horizon_pos m
  refine ⟨?_,fun d _ hd => Growth.exists_period ((Growth.bounded a le_rfl).resolve_left nontriv)
    hh d hd.le⟩
  unfold stop
  exact le_trans (show 2 ≤ 32 * 1 * 1 by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hh)

end WilliamsSSE.Paper.Obstruction
end
