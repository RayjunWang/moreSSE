import Paper.PlaceQuotient

/-! # Number of generators of the full signed group modulo p-th powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central.Criteria
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Matrix Polynomial NumberField
variable {n m l k p d r : ℕ} {A : Mat n n} {M N : ZMat n}

variable {L : Type} [AddCommGroup L] {H : Type} [Group H] {V : Type} [AddCommGroup V]
  [Module (ZMod p) V]

theorem covers {f : H →* Multiplicative L} (h : Function.Injective f) (u : H →* Multiplicative V) :
    ∃ F : ModN (↥(lattice f)) p →ₗ[ZMod p] V, ∀ x : H, ∃ v, F v = (u x).toAdd := by
  have e : f.ker ≤ u.ker := by
    intro x a
    have t : x=1 := h (a.trans (map_one f).symm)
    rw [t]
    exact u.ker.one_mem
  refine ⟨linearize (liftLog e),fun x => ?_⟩
  let z : lattice f := ⟨(f x).toAdd,x,rfl⟩
  refine ⟨ModN.mkQ p z,?_⟩
  rw [linearize_mk]
  exact respects e (x:=Classical.choose z.property) (y:=x) (Classical.choose_spec z.property)

variable [Fact p.Prime]

theorem dimension {D : Type} [AddCommGroup D] [Module (ZMod p) D] [Module.Finite (ZMod p) D]
    (F : D →ₗ[ZMod p] V) {z : V} (a : p ≠ 2 → z = 0)
    (e : ∀ x, ∃ v, x=F v ∨ x=z+F v) :
    Module.Finite (ZMod p) V ∧
    Module.finrank (ZMod p) V ≤ Module.finrank (ZMod p) D + if p=2 then 1 else 0 := by
  by_cases b : p=2
  · let f := (LinearMap.toSpanSingleton (ZMod p) V z).coprod F
    have t : Function.Surjective f := by
      intro x
      obtain ⟨v,h|h⟩ := e x
      · exact ⟨(0,v),by simp [f,h]⟩
      · exact ⟨(1,v),by simp [f,h]⟩
    refine ⟨Module.Finite.of_surjective f t,(LinearMap.finrank_le_finrank_of_surjective t).trans ?_⟩
    rw [Module.finrank_prod,Module.finrank_self,if_pos b,Nat.add_comm]
  · have t : Function.Surjective F := by
      intro x
      obtain ⟨v,h⟩ := e x
      exact ⟨v,by symm; simpa [a b] using h⟩
    rw [if_neg b,Nat.add_zero]
    exact ⟨Module.Finite.of_surjective F t,LinearMap.finrank_le_finrank_of_surjective t⟩

omit [Fact p.Prime] in
theorem neg_trivial [hp : Fact p.Prime] (A : Mat n n) (a : p ≠ 2) [NeZero n]
    [Fact (Irreducible (poly A))] :
    (project (group A false) p (negative A)).toAdd = 0 := by
  have e : project (group A false) p (negative A) = 1 := by
    apply (project_eq _).mpr
    refine ⟨negative A,?_⟩
    obtain ⟨k,h⟩ := hp.out.odd_of_ne_two a
    rw [h,pow_succ,pow_mul,neg_square,one_pow,one_mul]
  rw [e]
  rfl

end WilliamsSSE.Paper.Central.Criteria
end
