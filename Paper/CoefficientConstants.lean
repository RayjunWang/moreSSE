import Paper.CoefficientFlat
import Paper.CoefficientCyclic

/-! # Excising the constant ideal in a split extension -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

variable {ε : R →+* ℤ}

def sectionMap (ε : R →+* ℤ) := (push (Int.castRingHom R)).comp (push ε)

theorem section_eq (ε : R →+* ℤ) (z : St R) : push ε (sectionMap ε z)=push ε z := by
  have h : ε.comp (Int.castRingHom R) = RingHom.id ℤ := RingHom.ext_int _ _
  rw [sectionMap,MonoidHom.comp_apply,← MonoidHom.comp_apply (push ε) (push (Int.castRingHom R)),
    push_comp,h,push_id,MonoidHom.id_apply]

theorem Split.conjugate (d : Split ε a t) (v : g (top a t)=1)
    (c : (ε a:R)=a) (ij : i ≠ j) (z : St R) (m : ℤ) :
    g (z*root i j (m*a)*z⁻¹) = g (sectionMap ε (z*root i j (m*a)*z⁻¹)) := by
  have e : push ε ((sectionMap ε z)⁻¹ * z) = 1 := by
    rw [map_mul,map_inv,section_eq,inv_mul_cancel]
  have b := (mixed e d.ann (d.compatible v) ij).zpow_right m
  have y : sectionMap ε (root i j a) = root i j a := by
    rw [sectionMap,MonoidHom.comp_apply,push_root,push_root]
    exact congrArg (root i j) c
  rw [rint ij,map_mul (sectionMap ε),map_inv (sectionMap ε),map_mul (sectionMap ε),
    map_zpow (sectionMap ε),y]
  simp only [map_mul,map_inv,map_zpow]
  rw [map_mul,map_inv] at b
  have q := congrArg (fun w => g (sectionMap ε z) * w * (g z)⁻¹) b.eq
  simp only [← mul_assoc,mul_inv_cancel,mul_inv_cancel_right,one_mul] at q
  exact q

theorem Split.excision (d : Split ε a t) (c : (ε a:R)=a)
    (s : Function.Surjective f) (ker : ∀ x, f x=0 → a ∣ x)
    (e : push f z=1) (r : push ε z=1) : ∃ n : ℤ, (top a t)^n=z := by
  have proj : project (top a t) = 1 := opp_project (by decide : 0 ≠ 1) d.kill
  have := powers_normal proj
  let g := QuotientGroup.mk' (Subgroup.zpowers (top a t))
  have v : g (top a t)=1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  let H := g.eqLocus (g.comp (sectionMap ε))
  have k : ∀ i j : ℕ, i ≠ j → ∀ x : R, f x=0 → root i j x ∈ H.normalCore := by
    intro i j ij x h
    obtain ⟨y,rfl⟩ := ker x h
    obtain ⟨m,b,rfl⟩ := d.first y
    rw [mul_add,← mul_assoc a t,d.kill,zero_mul,add_zero,mul_comm a]
    exact fun u => d.conjugate v c ij u m
  have eq : g z = g (sectionMap ε z) := H.normalCore_le (in_kernel s H.normalCore k e)
  rw [sectionMap,MonoidHom.comp_apply,r,map_one,map_one] at eq
  exact Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff z).mp eq)

end WilliamsSSE.Paper.Coefficients
end
