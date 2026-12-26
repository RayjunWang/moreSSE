import Paper.NormalSites

/-!
# Extending independent phase choices and permutations to all marks
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

open scoped Classical
open Phase

theorem extend_phases {I J : Type} (e : J ↪ I) (L : I → Bridge.Z)
    (a : J → ℕ) (h : ∀ j, L (e j) = Polynomial.X^(a j))
    (v : ∀ j, Fin (a j)) (σ : Equiv.Perm J) (s : ∀ j, a (σ j) = a j) :
    ∃ δ : I → ℕ, ∃ τ : Equiv.Perm I, Admissible L δ ∧ L ∘ τ = L ∧
      (∀ j, δ (e j) = (v j).val ∧ τ (e j) = e (σ j)) ∧
      ∀ i ∉ Set.range e, δ i = 0 ∧ τ i = i := by
  let b := Equiv.ofInjective e e.injective
  let δ := fun i => if z : i ∈ Set.range e then (v (b.symm ⟨i,z⟩)).val else 0
  let τ := σ.extendDomain b
  have hit (j) : δ (e j) = (v j).val ∧ τ (e j) = e (σ j) := by
    constructor
    · unfold δ
      rw [dif_pos (Set.mem_range_self j)]
      change (v (b.symm (b j))).val = _
      rw [b.symm_apply_apply]
    · exact σ.extendDomain_apply_image b j
  have miss (i) (hi : i ∉ Set.range e) : δ i = 0 ∧ τ i = i :=
    ⟨dif_neg hi,σ.extendDomain_apply_not_subtype b hi⟩
  refine ⟨δ,τ,?_,?_,hit,miss⟩
  · intro i hi
    by_cases z : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := z
      refine ⟨a j - (v j).val,Nat.sub_pos_of_lt (v j).isLt,?_⟩
      rw [(hit j).1, Nat.add_sub_of_le (v j).isLt.le, h]
    rw [(miss i z).1] at hi
    exact False.elim (Nat.lt_irrefl _ hi)
  funext i
  change L (τ i) = L i
  by_cases z : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := z
    rw [(hit j).2,h,h,s]
  rw [(miss i z).2]

end WilliamsSSE.Paper.Normalization
end
