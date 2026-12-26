import Paper.Names

/-! # Identifying the exact phase at a switched cut -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
open Subdivision Periods Orbits
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {p : Matching I J} {n m k N j : ℕ} [NeZero j] {r R f : ℝ}
  {L : I → S} {d e : J → ℕ} {s : Estimate.Scale} {z w : S}
  {U V : HubMatrix I}
open scoped Fin.CommRing Fin.NatCast

variable {δ : I → ℕ} {r₀ : ℕ}

theorem powers {i j : ℕ} (h : (X : S)^i = X^j) : i=j := by
  have e := congrArg (coeff i) h
  by_contra u
  rw [coeff_X_pow,coeff_X_pow] at e
  split_ifs at e <;> first | contradiction | exact one_ne_zero e

theorem moving_name {D : Matrix I I S} {P Q : I → S}
    (cut : Cut p L d e)
    (src : ∀ l, δ (p.src l) = d l) (rest : ∀ i, (∀ l, i ≠ p.src l) → δ i = 0)
    (early : N < k) (a₀ : Phase.Ready s r R f k z w L D P Q)
    (mid : Valid U) (edges : SplitEdges N p d e U)
    (a : Expansion (code (hub z D P Q))) (b : Expansion (code U)) (c : Expansion (code V))
    (α : Fin m ≃ Option I ⊕ a.R) (β : Fin n ≃ Option I ⊕ b.R)
    (γ : Fin r₀ ≃ Option I ⊕ c.R)
    {v : Moves (number c.graph γ) (number b.graph β)}
    {u : Moves (number b.graph β) (number a.graph α)}
    (l : Observes N (paint (hidden p) none b.R) (paint (hidden p) none a.R) β α u)
    (r : Observes N (paint (hidden p.flip) none c.R) (paint (hidden p.flip) none b.R) γ β v) :
    Carries N L δ p.switch a c α γ (inverse (thenMove v u)) := by
  intro j _ y i h
  by_cases t : ∃ a, i = p.src a
  · obtain ⟨a',rfl⟩ := t
    have eq := powers ((cut.loops a').symm.trans h)
    obtain ⟨x,q,g⟩ := split_visit mid edges b β a' y eq (cut.pre a') (cut.post a')
    have hs : ¬ ∃ l, p.src a' = p.aux l := fun ⟨i,h⟩ => p.apart a' i h
    have ht : ¬ ∃ l, p.aux a' = p.flip.aux l := fun ⟨i,h⟩ => p.apart i a' h.symm
    refine ⟨(u j).iso.e x,seen (a:=b) (b:=a) l y _ _ hs q,?_⟩
    rw [Transport.apply,inverse_composite,then_apply,inverse_apply u,Equiv.symm_apply_apply,
      src,Matching.switch_src]
    exact seen (a:=b) (b:=c) r.back y _ _ ht g
  have hl : ¬ ∃ a, i = p.aux a := by
    rintro ⟨l,rfl⟩
    rw [cut.empty] at h
    exact (pow_ne_zero j (PowerSeries.X_ne_zero : (X:S) ≠ 0)) h.symm
  obtain ⟨x,q,_⟩ := mark_visit a₀ a α (y.trans_lt early) h
  refine ⟨x,q,?_⟩
  rw [inverse_composite,then_apply,Matching.other t hl,rest i (not_exists.mp t),Nat.cast_zero]
  exact seen (a:=b) (b:=c) r.back y _ _ t (seen (a:=a) (b:=b) l.back y _ _ hl q)

end WilliamsSSE.Paper.Decoration
end
