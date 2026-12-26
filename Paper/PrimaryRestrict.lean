import Paper.PrimaryFitting

/-! # Exactness on generalized eigenspaces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Primary
open Module LinearMap
variable {K M H T : Type} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T]
  {A U : End K M} {B V : End K H} {C W : End K T}
  {f : M →ₗ[K] H} {g : H →ₗ[K] T}

theorem preserves [FiniteDimensional K H] (p : ∀ x, f (A x)=B (f x))
    {x : M} (h : x ∈ space A) : f x ∈ space B := by
  apply killed (n:=finrank K M)
  rw [← along p,vanishes h,map_zero]

def inside [FiniteDimensional K H] (p : ∀ x, f (A x)=B (f x)) : space A →ₗ[K] space B :=
  (f.comp (space A).subtype).codRestrict (space B) (fun x => preserves p x.property)

theorem inside_onto [FiniteDimensional K M] [FiniteDimensional K H]
    (e : Function.Surjective f) (p : ∀ x, f (A x)=B (f x)) :
    Function.Surjective (inside p) := by
  intro v
  obtain ⟨x,q⟩ := e v.val
  obtain ⟨y,h,z,rfl⟩ := decompose A x
  rw [map_add,along p] at q
  refine ⟨⟨y,h⟩,Subtype.ext ?_⟩
  change f y=v.val
  have t : (B^finrank K M) (f z) ∈ space B := by
    rw [eq_sub_iff_add_eq'.mpr q]
    exact (space B).sub_mem v.property (preserves p h)
  have b := apart B _ (LinearMap.finrank_le_finrank_of_surjective e) t ⟨f z,rfl⟩
  rwa [b,add_zero] at q

theorem Exact.inside [FiniteDimensional K M] [FiniteDimensional K H] [FiniteDimensional K T]
    (e : Exact f g) (p : ∀ x, f (A x)=B (f x)) (q : ∀ x, g (B x)=C (g x)) :
    Exact (Primary.inside p) (Primary.inside q) := by
  refine ⟨fun _ _ w => Subtype.ext (e.inj (congrArg Subtype.val w)),inside_onto e.onto q,?_⟩
  intro y
  constructor
  · intro h
    obtain ⟨x,r⟩ := (e.mid y.val).mp (congrArg Subtype.val h)
    have t : x ∈ space A := by
      apply killed (n:=finrank K H)
      apply e.inj
      rw [map_zero,along p,r,vanishes y.property]
    exact ⟨⟨x,t⟩,Subtype.ext r⟩
  rintro ⟨x,rfl⟩
  exact Subtype.ext (e.zero _)

end WilliamsSSE.Paper.Primary
end
