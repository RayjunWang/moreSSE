import Paper.ShortAssembly
import Paper.IdentityAction

/-!
# The prescribed realization predicate on genuine two-sided paths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
open Stationary Decoration

/-- The same time correction matches the stationary column representative
and the given bijection of short periodic points. The homeomorphism must
also realize the decorations at every period, without a cutoff. -/
def Prescribed (g : D B ≃ₗ[ℤ] D A) (p : ShortMap N A B) : Prop :=
  let : TopologicalSpace (edgeGraph A).V := ⊥
  let : TopologicalSpace (edgeGraph B).V := ⊥
  ∃ (a : ℕ) (P : Mat m n) (u : Moves A B), Delayed A B a P u ∧
    Models g.toLinearMap P a ∧
    ∃ e : (edgeGraph A).X ≃ₜ (edgeGraph B).X,
      (∀ x k, e (shift x k) = shift (e x) k) ∧
      (∀ (d : ℕ) [NeZero d] (x : Point d A),
        e (periodicPath x) = periodicPath ((u d).functor x)) ∧
      ∀ x : ShortPaths N A, e x.val = (p.e x).val

theorem prescribed_iff (g : D B ≃ₗ[ℤ] D A) (p : ShortMap N A B) :
    Prescribed g p ↔ Induces g p.tables := by
  let : TopologicalSpace (edgeGraph A).V := ⊥
  let : TopologicalSpace (edgeGraph B).V := ⊥
  constructor
  · rintro ⟨a,P,u,w,h,e,_,q,r⟩
    refine ⟨a,P,u,w,h,ShortMap.tables_ext (fun i x => ?_)⟩
    apply include_inj i
    rw [ShortMap.eval_table]
    apply Subtype.ext
    rw [← r]
    exact (q (i.val+1) x.val).symm
  rintro ⟨a,P,u,w,h,t⟩
  obtain ⟨e,k,q,_⟩ := decorated_realization w
  refine ⟨a,P,u,w,h,e,k,q,fun x => ?_⟩
  obtain ⟨i,b,rfl⟩ := has_phase x
  rw [← ShortMap.eval_table,← t]
  exact q (i.val+1) b.val

end WilliamsSSE.Paper.Conjugacy
end
