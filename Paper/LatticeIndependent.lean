import Paper.LatticeFull

/-! # Independence of a lattice for the same rational action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {d : System E k} {w : E →ₗ[ℤ] E} {t : E →ₗ[ℤ] T}

def Full (f : M →ₗ[ℤ] H) := ∀ y : H, ∃ r : ℤ, r≠0 ∧ r • y ∈ LinearMap.range f

theorem first_inj (g : H →ₗ[ℤ] T) (u : Function.Injective t) :
    Function.Injective (first g t) := by
  rintro ⟨⟨x,y⟩,a⟩ ⟨⟨p,q⟩,b⟩ h
  change g x = t y at a
  change g p = t q at b
  exact Subtype.ext (Prod.ext h (u (a.symm.trans ((congrArg g h).trans b))))

theorem second_inj (t : E →ₗ[ℤ] T) (v : Function.Injective g) :
    Function.Injective (second g t) := by
  rintro ⟨⟨x,y⟩,a⟩ ⟨⟨p,q⟩,b⟩ h
  change g x = t y at a
  change g p = t q at b
  exact Subtype.ext (Prod.ext (v (a.trans ((congrArg t h).trans b.symm))) h)

theorem first_full (g : H →ₗ[ℤ] T) (u : Full t) : Full (first g t) := by
  intro x
  obtain ⟨r,h,y,e⟩ := u (g x)
  exact ⟨r,h,⟨(r • x,y),(map_smul g r x).trans e.symm⟩,rfl⟩

theorem second_full (t : E →ₗ[ℤ] T) (v : Full g) : Full (second g t) := by
  intro y
  obtain ⟨r,h,x,e⟩ := v (t y)
  exact ⟨r,h,⟨(x,r • y),e.trans (map_smul t r y).symm⟩,rfl⟩

theorem independent [Module.Free ℤ H] [Module.Finite ℤ H] [Module.Free ℤ E] [Module.Finite ℤ E]
    (hk : 0 < k) (hn : 0 < N) (v : Carries b c g) (r : Carries d c t)
    (h : Function.Injective g) (u : Function.Injective t) (l : Full g) (w : Full t) :
    b.character N=d.character N := by
  have x : Carries (joined v r).rest b (first g t) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have y : Carries (joined v r).rest d (second g t) := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact (x.cover hk hn (first_inj g u) (first_full g w)).trans
    (y.cover hk hn (second_inj t h) (second_full t l)).symm

end WilliamsSSE.Paper.LatticeCharacter
end
