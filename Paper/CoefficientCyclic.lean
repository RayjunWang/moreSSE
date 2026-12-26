import Paper.CoefficientPacked

/-! # A cyclic layer theorem for quotients of the integral ring -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

theorem powers_project (h : project z=1) (w : St R) (hw : w ∈ Subgroup.zpowers z) :
    project w = 1 := by
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  rw [map_zpow,h,one_zpow]

theorem powers_normal (h : project z=1) : (Subgroup.zpowers z).Normal := by
  refine ⟨fun x hx y => ?_⟩
  rw [← (kernel_central (powers_project h x hx) y).eq,mul_inv_cancel_right]
  exact hx

theorem powers_check (h : project z=1) [(Subgroup.zpowers z).Normal] (w : St R)
    (e : QuotientGroup.mk' (Subgroup.zpowers z) w=1) : project w=1 :=
  powers_project h w ((QuotientGroup.eq_one_iff w).mp e)

theorem cyclic_map (d : Data t η) (s : Function.Surjective f)
    (e : push (killIdeal η) z=1) (u : project (push f z)=1) :
    ∃ n : ℤ, (push f (top η t))^n=push f z := by
  have h : project (top η t) = 1 := opp_project (by decide : 0 ≠ 1) d.kill
  have h' := push_kernel f s h
  have := powers_normal h
  have := powers_normal h'
  let a := QuotientGroup.mk' (Subgroup.zpowers (top η t))
  let b := QuotientGroup.mk' (Subgroup.zpowers (push f (top η t)))
  have k : Pair a b f η t := by
    refine ⟨(QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _),
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _),powers_check h,
      powers_check h',?_⟩
    intro w e
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff w).mp e)
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers_iff.mpr
      ⟨n,(map_zpow ..).symm⟩)
  obtain ⟨p,hp⟩ := (kernel_in d k.htop (killIdeal η) Ideal.Quotient.mk_surjective
    (fun x hx => by
      obtain ⟨r,rfl⟩ := (kills η x).mp hx
      exact ⟨r,mul_comm ..⟩) e).pack d
  obtain ⟨_,hv⟩ := hp p le_rfl
  exact Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp (packed d k hv u))

theorem layer {π : S →+* T} (d : Data t η) (s : Function.Surjective f)
    (onto : Function.Surjective π) (ker : ∀ x, π x=0 → f η ∣ x)
    {w : St S} (e : push π w=1) (u : project w=1) :
    ∃ n : ℤ, (push f (top η t))^n=w := by
  obtain ⟨z,k,rfl⟩ := lift_word s onto ker e
  exact cyclic_map d s k u

end WilliamsSSE.Paper.Coefficients
end
