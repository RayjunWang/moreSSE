import Paper.ClearingDirectLimit

/-! # Maps on the intrinsic stable spaces -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}
variable {u : Base A r q π} {v : Base B s q ρ}

def space (π : Matrix I I ℚ) : Submodule ℚ (I → ℚ) where
  carrier := {x | Stable π x}
  zero_mem' := zero_vecMul _
  add_mem' := by
    intro x y hx hy
    change x ᵥ* π=x at hx
    change y ᵥ* π=y at hy
    rw [Set.mem_ofPred_eq,Stable,add_vecMul,hx,hy]
  smul_mem' := by
    intro c x hx
    change x ᵥ* π=x at hx
    rw [Set.mem_ofPred_eq,Stable,smul_vecMul,hx]

omit [DecidableEq I] in
theorem stable (x : space π) : x.val ᵥ* π = x.val := x.property

def project (u : Base A r q π) : (I → ℚ) →ₗ[ℚ] space π where
  toFun x := ⟨x ᵥ* π,by
    change (x ᵥ* π) ᵥ* π = x ᵥ* π
    rw [vecMul_vecMul,u.fitting.idem]⟩
  map_add' := fun x y => Subtype.ext (add_vecMul π x y)
  map_smul' := fun c x => Subtype.ext (smul_vecMul c x π)

theorem project_val (u : Base A r q π) (x : space π) :
    project u x.val = x := Subtype.ext (stable x)

def tick (u : Base A r q π) : (space π) →ₗ[ℚ] space π where
  toFun x := ⟨x.val ᵥ* step A,by
    change (x.val ᵥ* step A) ᵥ* π = x.val ᵥ* step A
    rw [vecMul_vecMul,u.fitting.comm.eq,← vecMul_vecMul,stable]⟩
  map_add' := fun x y => Subtype.ext (add_vecMul _ _ _)
  map_smul' := fun c x => Subtype.ext (smul_vecMul c _ _)

theorem tick_project (u : Base A r q π) (x : I → ℚ) :
    project u (x ᵥ* step A) = tick u (project u x) := by
  apply Subtype.ext
  change (x ᵥ* step A) ᵥ* π = (x ᵥ* π) ᵥ* step A
  rw [vecMul_vecMul,vecMul_vecMul,u.fitting.comm.eq]

theorem bijective (u : Base A r q π) : Function.Bijective (tick u) := by
  have h : Function.Injective (tick u) := by
    intro x y e
    apply Subtype.ext
    apply u.cancel (j := 1) (stable x) (stable y)
    rw [pow_one]
    exact congrArg Subtype.val e
  exact ⟨h,LinearMap.injective_iff_surjective.mp h⟩

end WilliamsSSE.Paper.Clearing
end
