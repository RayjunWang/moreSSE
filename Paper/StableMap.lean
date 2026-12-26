import Paper.StableWatch

/-! # The enlarged order obeys the clearing and support identities -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open WilliamsSSE.Filtered Williams.PositiveDelay
variable [Algebra ℚ E] {J : Type} [Fintype J] [DecidableEq J]
  {R : Subring (Matrix J J ℤ)} {T U X : R} {C : Matrix J J ℕ}
  {ι : E →ₐ[ℚ] Matrix J J ℚ} {i : R →+* E}

theorem Projection.timing (p : Projection (i T) P n)
    (compat : ∀ x, ι (i x)=up x.val) (v : up T.val=Corner.timeOf C^q) :
    Corner.Clock (adjoin i.range p) (clock (i T) P) C (watch ι P) T q n := by
  refine ⟨v,fun x => ?_,?_⟩
  · rw [observe,p.clock_mul,map_mul,compat,observe]
  intro x g
  have z : i T ∈ i.range := ⟨T,rfl⟩
  obtain ⟨X,h⟩ := p.cleared z g
  exact ⟨X,by rw [Corner.Reads,← compat,h,map_mul,map_pow,compat,observe]⟩

theorem Projection.mark (p : Projection (i T) P n)
    (compat : ∀ x, ι (i x)=up x.val) (v : U*U=U) (c : Commute T U) :
    Corner.Mark (watch ι P) T n (P*i U) U := by
  have l : i U*i U=i U := by rw [← map_mul,v]
  refine ⟨?_,?_,?_,c⟩
  · rw [← compat,observe,← mul_assoc,p.fixed,← map_mul,← mul_assoc,
      ← (p.central _).eq,mul_assoc,l]
  · rw [← compat,observe,← mul_assoc,p.fixed,← map_mul,mul_assoc,l]
  rw [Corner.Reads,← compat,observe,← mul_assoc,p.fixed,← compat,← map_pow,← map_mul,map_mul i,
    map_pow i,← mul_assoc,p.right]

theorem view_cleared
    (compat : ∀ x, ι (i x)=up x.val) (v : P*x=x)
    (s : (i T)^m*x=i X) : Corner.Reads (watch ι P) T m x X := by
  rw [Corner.Reads,← compat,← s,map_mul,map_pow,compat,observe,v]

end WilliamsSSE.Paper.StableOrder
end
