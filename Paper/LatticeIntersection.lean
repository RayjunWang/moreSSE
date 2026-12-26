import Paper.LatticeDelayed

/-! # Restricting a full lattice to the kernel and the image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {v w x y : SG.Vector N}
variable {d : System E k} {i : E →ₗ[ℤ] H} {p : E →ₗ[ℤ] T}

theorem Carries.kernel (h : Carries d c p) : Invariant d (LinearMap.ker p) := by
  constructor
  · intro x u
    rw [LinearMap.mem_ker,h.time,LinearMap.mem_ker.mp u,map_zero]
  · intro x u
    rw [LinearMap.mem_ker,h.up,LinearMap.mem_ker.mp u,map_zero]
  intro x u
  rw [LinearMap.mem_ker,h.down,LinearMap.mem_ker.mp u,map_zero]

theorem Carries.to_image (h : Carries d c p) :
    Carries d h.range.rest p.rangeRestrict :=
  ⟨fun x => Subtype.ext (h.time x),fun x => Subtype.ext (h.up x),fun x => Subtype.ext (h.down x)⟩

theorem image_sequence (p : E →ₗ[ℤ] T) :
    Sequence (LinearMap.ker p).subtype p.rangeRestrict := by
  refine ⟨Subtype.val_injective ,LinearMap.range_eq_top.mp p.range_rangeRestrict,?_⟩
  intro y
  constructor
  · intro r
    exact ⟨⟨y,congrArg (LinearMap.range p).subtype r⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact Subtype.ext x.property

theorem image_full (q : Full i) (t : Function.Surjective g) :
    Full (LinearMap.range (g.comp i)).subtype := by
  intro z
  obtain ⟨y,rfl⟩ := t z
  obtain ⟨r,u,x,e⟩ := q y
  have h : r • g y ∈ LinearMap.range (g.comp i) :=
    ⟨x,(congrArg g e).trans (map_smul g r y)⟩
  exact ⟨r,u,⟨r • g y,h⟩,rfl⟩

def Sequence.intersection (s : Sequence f g) (i : E →ₗ[ℤ] H) :
    LinearMap.ker (g.comp i) →ₗ[ℤ] M :=
  (i.comp (LinearMap.ker (g.comp i)).subtype).codRestrictOfInjective f s.inj
    (fun x => (s.middle _).mp x.property)

theorem Sequence.included (s : Sequence f g) (i : E →ₗ[ℤ] H)
    (x : LinearMap.ker (g.comp i)) : f (s.intersection i x)=i x.val :=
  LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ _

theorem intersection_inj (s : Sequence f g) (e : Function.Injective i) :
    Function.Injective (s.intersection i) := by
  intro x y h
  exact Subtype.ext (e ((s.included i x).symm.trans ((congrArg f h).trans (s.included i y))))

theorem intersection_full (s : Sequence f g) (e : Full i) : Full (s.intersection i) := by
  intro x
  obtain ⟨r,u,l,q⟩ := e (f x)
  have h : l ∈ LinearMap.ker (g.comp i) := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,q,map_smul,s.zero,smul_zero]
  exact ⟨r,u,⟨l,h⟩,s.inj ((s.included i _).trans (q.trans (map_smul f r x).symm))⟩

end WilliamsSSE.Paper.LatticeCharacter
end
