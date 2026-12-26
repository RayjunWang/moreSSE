import Paper.LatticeInvariant

/-! # Refining an inclusion by the preimage of an invariant subgroup -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {S : Submodule ℤ T}

def Sequence.part (s : Sequence f g) (S : Submodule ℤ T) : M →ₗ[ℤ] S.comap g :=
  f.codRestrict _ (fun x => (Submodule.mem_comap.mpr (by rw [s.zero];exact S.zero_mem)))

def restrictMap (g : H →ₗ[ℤ] T) (S : Submodule ℤ T) : S.comap g →ₗ[ℤ] S :=
  (g.comp (S.comap g).subtype).codRestrict S (fun x => x.property)

theorem Sequence.inner (s : Sequence f g) (S : Submodule ℤ T) :
    Sequence (s.part S) (restrictMap g S) := by
  constructor
  · intro x y e
    exact s.inj (congrArg (S.comap g).subtype e)
  · intro z
    obtain ⟨y,e⟩ := s.onto z.val
    exact ⟨⟨y,show g y ∈ S by rw [e];exact z.property⟩,Subtype.ext e⟩
  intro y
  constructor
  · intro h
    obtain ⟨x,d⟩ := (s.middle y.val).mp (congrArg S.subtype h)
    exact ⟨x,Subtype.ext d⟩
  rintro ⟨x,rfl⟩
  exact Subtype.ext (s.zero x)

theorem Sequence.outer (s : Sequence f g) (S : Submodule ℤ T) :
    Sequence (S.comap g).subtype (S.mkQ.comp g) := by
  refine ⟨Subtype.val_injective,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := S.mkQ_surjective x
    obtain ⟨y,rfl⟩ := s.onto z
    exact ⟨y,rfl⟩
  intro y
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun e => ⟨⟨y,e⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩

theorem part_carries (s : Sequence f g) (v : Invariant c S)
    (x : Carries a b f) (y : Carries b c g) :
    Carries a (v.preimage y).rest (s.part S) :=
  ⟨fun i => Subtype.ext (x.time i),fun i => Subtype.ext (x.up i),fun i => Subtype.ext (x.down i)⟩

theorem restrict_carries (v : Invariant c S) (y : Carries b c g) :
    Carries (v.preimage y).rest v.rest (restrictMap g S) :=
  ⟨fun i => Subtype.ext (y.time i.val),fun i => Subtype.ext (y.up i.val),
    fun i => Subtype.ext (y.down i.val)⟩

end WilliamsSSE.Paper.LatticeCharacter
end
