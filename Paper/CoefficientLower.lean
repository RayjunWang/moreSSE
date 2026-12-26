import Paper.CoefficientRing

/-! # The integral tower surjects at every truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}

theorem lower_id (N q : ℕ) : lower q (le_refl N) = RingHom.id (ModRing N q) := by
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := onto_mod _ _ x
  obtain ⟨P,rfl⟩ := Williams.Layer.onto _ a
  rw [lower_mod,downgrade_reduce,RingHom.id_apply]

theorem lower_comp (q : ℕ) (e : M ≤ N) (v : D ≤ M) :
    (lower q v).comp (lower q e) = lower q (v.trans e) := by
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := onto_mod _ _ x
  obtain ⟨P,rfl⟩ := Williams.Layer.onto _ a
  rw [RingHom.comp_apply,lower_mod,downgrade_reduce,lower_mod,downgrade_reduce,
    lower_mod,downgrade_reduce]

theorem commute_lower (q : ℕ) (e : M ≤ N) (z : St (RingAt N)) :
    push (lower q e) (push (modOut N q) z) =
      push (modOut M q) (push (downgrade e) z) := by
  rw [pushed,pushed,show (lower q e).comp (modOut N q) =
    (modOut M q).comp (downgrade e) from RingHom.ext (lower_mod e)]

theorem extend (e : M ≤ N) (v : SG.Vector M) : ∃ w, SG.project e w = v := by
  refine ⟨fun i => if g : i.val < M then v ⟨i.val,g⟩ else 0,?_⟩
  funext i
  simp [SG.project,i.isLt]

theorem lift_integral (k : 0 < M) (e : M ≤ N) {z : St (RingAt M)}
    (v : Relative (aug k) z) : ∃ w, Relative (aug (k.trans_le e)) w ∧ push (downgrade e) w = z := by
  obtain ⟨a,u⟩ := Layers.onto k ⟨z,v⟩
  obtain ⟨b,rfl⟩ := extend e a
  exact ⟨_,(encode (k.trans_le e) b).property,
    (truncate k (k.trans_le e) e b).trans (congrArg Subtype.val u)⟩

theorem level_one {z : St (RingAt N)} (v : Relative (aug h) z) :
    push (downgrade (show 1 ≤ N from h)) z=1 := by
  obtain ⟨a,u⟩ := Layers.onto h ⟨z,v⟩
  rw [← show (encode h a).val=z from congrArg Subtype.val u,truncate (by decide : 0 < 1) h]
  have e : SG.project (show 1 ≤ N from h) a = 0 := by
    funext i
    obtain ⟨i,u⟩ := i
    obtain rfl : i=0 := by omega
    exact Subsingleton.elim (α:=Fin 1) _ _
  rw [e,encode_zero]
  rfl

end WilliamsSSE.Paper.Coefficients
end
