import Paper.PositiveMaps
import Paper.Character

/-!
# The matrix groupoid gives exactly the ordered direct-limit isomorphisms

Both directions use the natural cone. In particular there is no
irreducibility or nonsingularity hypothesis on the matrices.
-/

set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary

open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

variable {m n r : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

def Rep.linear (u : Rep A B) := delayed u.a u.lag.left

theorem Rep.models (u : Rep A B) : Models u.linear u.U u.a :=
  delayed_at u.a u.lag.left

theorem same_linear {u v : Rep A B} (h : u.Same v) : u.linear = v.linear := by
  obtain ⟨b,c,e,g⟩ := h
  have hx := u.models.raise b
  rw [g,Nat.add_comm u.a,e,Nat.add_comm] at hx
  exact hx.unique (v.models.raise c)

def linear : Actions A B → D B →ₗ[ℤ] D A :=
  Quotient.lift Rep.linear fun _ _ h => same_linear h

theorem linear_injective : Function.Injective (linear (A:=A) (B:=B)) := by
  intro x y h
  obtain ⟨u,rfl⟩ := cases_action x
  obtain ⟨v,rfl⟩ := cases_action y
  change u.linear = v.linear at h
  exact action_eq.mpr (Models.same u.models (h.symm ▸ v.models))

theorem linear_comp (x : Actions A B) (y : Actions B C) :
    linear (compose x y) = (linear x).comp (linear y) := by
  obtain ⟨u,rfl⟩ := cases_action x
  obtain ⟨v,rfl⟩ := cases_action y
  exact (u.comp v).models.unique (u.models.comp v.models)

theorem linear_id (A : Mat m m) : linear (action (Rep.idRep A)) = LinearMap.id := by
  have h := Models.id A 0
  rw [pow_zero] at h
  exact (Rep.idRep A).models.unique h

theorem linear_time (x : Actions A B) (z : D B) :
    linear x (time B z) = time A (linear x z) := by
  obtain ⟨u,rfl⟩ := cases_action x
  exact delayed_time u.a u.lag.left _

theorem linear_cone (x : Actions A B) {z : D B} (hz : cone B z) : cone A (linear x z) := by
  obtain ⟨u,rfl⟩ := cases_action x
  exact delayed_cone u.a u.lag.left hz

def equiv (x : Actions A B) : D B ≃ₗ[ℤ] D A :=
  LinearEquiv.ofLinearMap (linear x) (linear (reverse x))
    (by rw [← linear_comp,compose_reverse,linear_id])
    (by rw [← linear_comp,reverse_compose,linear_id])

def Ordered (e : D B ≃ₗ[ℤ] D A) : Prop :=
  (∀ z, e (time B z) = time A (e z)) ∧ (∀ z, cone B z ↔ cone A (e z))

theorem ordered_equiv (x : Actions A B) : Ordered (equiv x) := by
  refine ⟨linear_time x,fun z => ⟨linear_cone x,fun h => ?_⟩⟩
  have h' := linear_cone (reverse x) h
  change cone B ((equiv x).symm (equiv x z)) at h'
  rwa [LinearEquiv.symm_apply_apply] at h'

theorem Ordered.inv {e : D B ≃ₗ[ℤ] D A} (h : Ordered e) : Ordered e.symm := by
  constructor
  · intro z
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,h.1,LinearEquiv.apply_symm_apply]
  · intro z
    simpa only [LinearEquiv.apply_symm_apply] using (h.2 (e.symm z)).symm

theorem Ordered.join {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}
    (h : Ordered e) (g : Ordered f) : Ordered (f.trans e) := by
  constructor
  · intro z
    simp only [LinearEquiv.trans_apply,g.1,h.1]
  · intro z
    exact (g.2 z).trans (h.2 (f z))

theorem Ordered.matrix {e : D B ≃ₗ[ℤ] D A} (h : Ordered e) :
    ∃ (U : Mat m n) (a : ℕ), A*U=U*B ∧ Models e.toLinearMap U a :=
  positive_matrix e.toLinearMap (fun z => (h.2 z).mp) h.1

theorem Ordered.representative {e : D B ≃ₗ[ℤ] D A} (h : Ordered e) :
    ∃ u : Rep A B, Models e.toLinearMap u.U u.a := by
  obtain ⟨U,a,hU,hF⟩ := h.matrix
  obtain ⟨V,b,hV,hG⟩ := h.inv.matrix
  have ha : Models (LinearMap.id : D A →ₗ[ℤ] D A) (U*V) (a+b) := by
    have hf := hF.comp hG
    have hi : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun z => e.apply_symm_apply z)
    rwa [hi] at hf
  have hb : Models (LinearMap.id : D B →ₗ[ℤ] D B) (V*U) (b+a) := by
    have hg := hG.comp hF
    have hi : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext (fun z => e.symm_apply_apply z)
    rwa [hi] at hg
  obtain ⟨i,hi⟩ := ha.id_pow
  obtain ⟨j,hj⟩ := hb.id_pow
  have hw : Lag A B (A^i*U) (B^j*V) (j+i+(a+b)) := by
    constructor
    · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,hU,
        Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,hV,
        Matrix.mul_assoc]
    · rw [← shift_product hU,Nat.add_comm i j,pow_add A j i,Matrix.mul_assoc,hi,
        ← pow_add,← pow_add,Nat.add_assoc]
    · rw [← shift_product hV,Nat.add_comm j i,pow_add B i j,Matrix.mul_assoc,hj,
        ← pow_add,← pow_add,Nat.add_assoc,Nat.add_comm b a]
  exact ⟨⟨_,_,_,_,hw⟩,hF.raise i⟩

theorem corresponds (e : D B ≃ₗ[ℤ] D A) :
    Ordered e ↔ ∃! x : Actions A B, equiv x = e := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := h.representative
    have he : equiv (action u) = e :=
      LinearEquiv.toLinearMap_injective (u.models.unique hu)
    refine ⟨action u,he,fun x hx => linear_injective ?_⟩
    exact congrArg LinearEquiv.toLinearMap (hx.trans he.symm)
  · rintro ⟨x,rfl,_⟩
    exact ordered_equiv x

end WilliamsSSE.Paper.Stationary
end
