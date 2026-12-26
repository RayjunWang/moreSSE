import Paper.LatticeTheta

/-! # Splitting a short exact sequence of finite free abelian groups -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}

variable {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

structure Sequence (f : M →ₗ[ℤ] H) (g : H →ₗ[ℤ] T) : Prop where
  inj : Function.Injective f
  onto : Function.Surjective g
  middle : ∀ y, g y=0 ↔ ∃ x, f x=y

theorem Sequence.zero (a : Sequence f g) (x : M) : g (f x) = 0 :=
  (a.middle _).mpr ⟨x,rfl⟩

theorem Sequence.split [Module.Free ℤ T] (h : Sequence f g) :
    ∃ e : (M × T) ≃ₗ[ℤ] H, (∀ x, e (x,0)=f x) ∧ ∀ v, (e.symm v).2=g v := by
  obtain ⟨i,q⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h.onto)
  have d (z : T) : g (i z)=z := DFunLike.congr_fun q z
  let s := f.coprod i
  have t (v : M × T) : g (s v) = v.2 := by
    change g (f v.1 + i v.2)=_
    rw [map_add,h.zero,d,zero_add]
  have inj : Function.Injective s := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ u
    have b : z=0 := by simpa only [t,map_zero] using congrArg g u
    subst z
    change f x+i 0=0 at u
    rw [map_zero,add_zero] at u
    rw [h.inj (u.trans (map_zero f).symm)]
    rfl
  have onto : Function.Surjective s := by
    intro v
    obtain ⟨x,a⟩ := (h.middle (v-i (g v))).mp (by rw [map_sub,d,sub_self])
    exact ⟨(x,g v),show f x + i (g v)=v by rw [a,sub_add_cancel]⟩
  let e := LinearEquiv.ofBijective s ⟨inj,onto⟩
  refine ⟨e,fun x => ?_,fun v => ?_⟩
  · change f x+i 0=f x
    rw [map_zero,add_zero]
  have a := t (e.symm v)
  change g (e (e.symm v))=_ at a
  rwa [e.apply_symm_apply,eq_comm] at a

end WilliamsSSE.Paper.LatticeCharacter
end
