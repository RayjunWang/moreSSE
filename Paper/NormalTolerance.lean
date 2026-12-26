import Paper.NormalResidue

/-!
# Uniform subexponential loss, in the quantified form used in Section 6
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

theorem eventual_loss {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ T : ℕ in atTop,
      1 ≤ uniformLoss T ∧
      uniformLoss T ≤ Real.exp (δ * (Timing.length T + 1 : ℕ)) := by
  filter_upwards [large_budget 1,loss_limit.eventually (gt_mem_nhds e)] with T a b
  have d : 1 ≤ uniformLoss T := one_le_pow₀ a
  refine ⟨d,?_⟩
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le d)]
  exact ((div_lt_iff₀ (by positivity)).mp b).le

theorem eventual_size (f : Normalizes A B N) (M : ℕ) {δ : ℝ} (e : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
      (_ : DecidableEq I) (_ : DecidableEq J) (t : Pin I) (q : Pin J)
      (l j : ℕ) (h ν R₀ ρ : ℝ) (p : Parameters t q m N l j h ν R₀ ρ)
      (S U : Scalar) (X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U) (Y : Equipped X p.c),
      Together T A B p Y ∧ M < Fintype.card (Stations X.L) ∧
      (Fintype.card (Stations X.L) : ℝ) ≤ Real.exp (δ * (T^5 + 1 : ℕ)) := by
  obtain ⟨L,H,fL,fH,dL,dH,t,q,P,Q,l,h,ν,R₀,u,b,j,_,_,_,_,_,_,ρ,r⟩ := f
  filter_upwards [r,eventual_loss e,eventually_ge_atTop M] with T a s tM
  obtain ⟨p,S,U,X,Y,z⟩ := a
  exact ⟨L,H,fL,fH,dL,dH,t,q,l,j,h,ν,R₀,ρ,p,S,U,X,Y,z,tM.trans_lt z.estimates.many,
    z.estimates.few.trans s.2⟩

end WilliamsSSE.Paper.Normalization
end
