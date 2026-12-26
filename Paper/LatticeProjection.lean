import Paper.LatticeSpan

/-! # Intersections and images of admissible lattices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {i n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}
variable {S : Submodule ℤ M} {A U : End ℤ M}

theorem maps_later (u : Commute A U) (h : S ≤ S.comap (A^i * U)) :
    Set.MapsTo U (Localized A S) (Localized A S) := by
  rintro x ⟨j,p⟩
  refine ⟨i+j,?_⟩
  rw [pow_add,Module.End.mul_apply,← Module.End.mul_apply (A^j) U,
    (u.pow_left j).eq,Module.End.mul_apply]
  exact h p

theorem admissible (p : S.FG) (t : Full S.subtype) (h : Invariant (a.scale i) S) :
    Admits a S :=
  ⟨p,t,h.time,maps_later a.comm (i:=i) (fun _ e => h.up e),
    maps_later a.rev (i:=i) (fun _ e => h.down e)⟩

theorem Invariant.image (p : Invariant a S) (u : Carries a b f) :
    Invariant b (S.map f) := by
  constructor
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨_,p.time h,u.time x⟩
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨_,p.up h,u.up x⟩
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,p.down h,u.down x⟩

theorem Admits.image (p : Admits a S) (u : Carries a b f) (q : Function.Surjective f) :
    Admits b (S.map f) := by
  obtain ⟨i,r⟩ := p.clear
  apply admissible (p.finite.map f) _ (r.image (u.scale i))
  intro y
  obtain ⟨x,rfl⟩ := q y
  obtain ⟨d,e,v⟩ := p.full x
  rw [S.range_subtype] at v
  rw [Submodule.range_subtype]
  exact ⟨d,e,d • x,v,map_smul f d x⟩

theorem Admits.preimage {D : Submodule ℤ H} (p : Admits b D) (u : Carries a b f)
    (q : Function.Injective f) : Admits a (D.comap f) := by
  obtain ⟨i,r⟩ := p.clear
  apply admissible _ _ (r.preimage (u.scale i))
  · rw [← Module.Finite.iff_fg]
    have m : Module.Finite ℤ D := Module.Finite.iff_fg.mpr p.finite
    apply Module.Finite.of_injective (restrictMap f D)
    exact fun x y e => Subtype.ext (q (congrArg D.subtype e))
  intro x
  obtain ⟨d,e,v⟩ := p.full (f x)
  rw [D.range_subtype] at v
  rw [Submodule.range_subtype]
  exact ⟨d,e,Submodule.mem_comap.mpr (by rw [map_smul];exact v)⟩

end WilliamsSSE.Paper.LatticeCharacter
end
