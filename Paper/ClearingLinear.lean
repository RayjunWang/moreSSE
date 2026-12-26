import Paper.ClearingAmbient

/-! # The reverse implication on intrinsic stable spaces -/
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

variable {L : ℕ}

def Map.onImage (h : Map A B r s L π ρ X) : space π →ₗ[ℚ] space ρ where
  toFun x := ⟨x.val ᵥ* X,by
    change (x.val ᵥ* X) ᵥ* ρ = x.val ᵥ* X
    rw [vecMul_vecMul,h.range]⟩
  map_add' := fun _ _ => Subtype.ext (add_vecMul X _ _)
  map_smul' := fun c _ => Subtype.ext (smul_vecMul c _ X)

def Iso.equiv (h : Iso A B r s L π ρ X W) : space π ≃ₗ[ℚ] space ρ where
  __ := h.forward.onImage
  invFun := h.reverse.onImage
  left_inv := fun x => Subtype.ext (h.invert (stable x))
  right_inv := fun y => Subtype.ext (h.swap.invert (stable y))

theorem Iso.intrinsic (u : Base A r q π) (v : Base B s q ρ)
    (h : Iso A B r s L π ρ X W) : FilteredIso u v L h.equiv where
  time x := by
    apply Subtype.ext
    change (x.val ᵥ* step A) ᵥ* X = (x.val ᵥ* X) ᵥ* step B
    rw [vecMul_vecMul,vecMul_vecMul,h.forward.comm]
  group x := by
    constructor
    · exact h.forward.integral _
    · intro t
      have e := h.reverse.integral (x.val ᵥ* X) t
      rwa [h.invert (stable x)] at e
  filter x H t := by
    constructor
    · exact h.forward.filter _ (stable x) H t
    · intro p
      have e := h.reverse.filter (x.val ᵥ* X) (stable (h.equiv x)) H t p
      rwa [h.invert (stable x)] at e

theorem intrinsic_of_lag (u : Base A r q π) (v : Base B s q ρ)
    (h : Lag A B U V (q*k)) (l : Williams.PositiveDelay.Allowed r s (ints U))
    (t : Williams.PositiveDelay.Allowed s r (ints V)) (hl : 0 < L) :
    ∃ f : space π ≃ₗ[ℚ] space ρ, FilteredIso u v L f ∧
      ∀ x, (f x).val = x.val ᵥ* rat (ints U) := by
  obtain ⟨W,g,w⟩ := from_lag u v h l t
  have c := g.reperiod u.order hl
  exact ⟨c.equiv,c.intrinsic u v,fun x => w _ (stable x)⟩

end WilliamsSSE.Paper.Clearing
end
