import Paper.Assigned

/-! # Independent period choices with a designated permutation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix Phase
open Williams.Subdivision Williams.Action Williams.Rounding.Hub Bridge
open Williams.PositiveDelay
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M : Type} [AddCommGroup M] [Module Z M]
  {q q' : Board I} {z : Z} {P Q : Matrix I I Z}
  {s : Estimate.Scale} {h r R f : ℝ} {k m n : ℕ} {w : S} {L : I → S}
  {g : Slots I → M} {σ : Equiv.Perm I}
open Equiv Detection Williams.Restriction.Truncation Estimate
variable {L₀ : I → Z} {v : Slots I → M} {p : Matching I J} {d e : J → ℕ}
  [Fintype K] [DecidableEq K] {A : Matrix K K ℕ} {u : K → M}
  {H : Matrix I I S} {α β : I → ℤ} {δ ε : I → ℕ} {N : ℕ}
  {o : Endpoint s r R f k z w L₀ A u}

open scoped Fin.CommRing Fin.NatCast

def Assignable (N : ℕ) (o : Endpoint s r R f k z w L₀ A u) (γ : Fin m ≃ Option I ⊕ o.b.R) : Prop :=
  ∀ (δ : I → ℕ) (σ : Perm I), Admissible L₀ δ → L₀ ∘ σ = L₀ →
    ∃ (o' : Endpoint s r R f k z w L₀ A u)
      (t : Linked k (refMat L₀ z) (o'.q.matrix z) (o.q.matrix z) o'.labels o.labels),
      Performs L₀ z t.first δ σ ∧ Sends N δ σ.symm o o' γ

theorem assignable (γ : Fin m ≃ Option I ⊕ o.b.R) (early : N < k)
    (v : Palette L₀ α β)
    (init : Model (turn (ints A)) u) (pole : HubPole r R f (series z) w)
    (hi : 0 < k) (vr : Radii s r R k) (n : (Fintype.card I:ℝ) ≤ s.L)
    (t : Estimate.Profile s r R k 7 15 α β H
      (leading f r o.q.entrance) (leading f r o.q.exit))
    (l : Zones α) (m : Zones β)
    (eqn : schur w o.q.D o.q.entrance o.q.exit = start (series ∘ L₀)-H) :
    Assignable N o γ := by
  intro δ σ h a
  let p := v.pairs h
  obtain ⟨e,b⟩ := v.cut h
  obtain ⟨τ,c,y⟩ := correction (p.exchange * σ) v.distinct
  have x : (L₀ ∘ p.switch) ∘ ⇑(p.exchange * σ * τ) = L₀ := by
    funext i
    change L₀ (p.switch (p.switch (σ (τ i)))) = L₀ i
    rw [p.twice,show L₀ (σ (τ i)) = L₀ (τ i) from congrFun a _]
    rcases v.unchanged c i with r|⟨r,j⟩
    · rw [r]
    · rw [r,j]
  have r : Separated p α := fun j => v.rows _ (h.ne _ j.property)
  have r' : Separated p β := fun j => v.cols _ (h.ne _ j.property)
  have rest : ∀ i, (∀ j, i ≠ p.src j) → δ i = 0 :=
    fun i g => Nat.eq_zero_of_not_pos fun t => g ⟨i,t⟩ rfl
  obtain ⟨o',q,w,t₀⟩ := assigned o γ early (δ:=δ) (p:=p) (d:=fun j => δ j)
    (fun _ => rfl) rest init b pole hi vr n t l m r r' eqn x y
  refine ⟨o',q,?_,?_⟩
  · rw [w]
    exact b.effective (z := z) (δ := δ) (fun _ => rfl) rest a τ (v.unchanged c)
  intro n η
  obtain ⟨t₁,d₁,m₁⟩ := t₀ η
  refine ⟨t₁,d₁,?_⟩
  intro j _ y i hit
  obtain ⟨l,x₀,x₁⟩ := m₁ j y i hit
  refine ⟨l,x₀,?_⟩
  have e₀ : (⇑(p.exchange*σ*τ).symm ∘ p.switch) i = σ.symm i := by
    apply (p.exchange*σ*τ).injective
    rw [Function.comp_apply,Equiv.apply_symm_apply]
    change p.switch i = p.switch (σ (τ (σ.symm i)))
    rcases v.unchanged c (σ.symm i) with z|⟨_,z⟩
    · rw [z,Equiv.apply_symm_apply]
    · have u : L₀ i = 0 := by simpa [z] using congrFun a (σ.symm i)
      change series (L₀ i) = _ at hit
      rw [u,map_zero] at hit
      exact False.elim (pow_ne_zero j (PowerSeries.X_ne_zero : (PowerSeries.X : S) ≠ 0) hit.symm)
  rw [e₀] at x₁
  exact x₁

end WilliamsSSE.Paper.Decoration
end
