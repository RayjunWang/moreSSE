import Paper.AssignedPalette
import Paper.MatchedVisits

/-! # Inert realization from a zero bill on named loops -/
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
  {A : Matrix (Fin m) (Fin m) ℕ} {u : Fin m → M}
  {H : Matrix I I S} {α β : I → ℤ} {δ ε : I → ℕ} {N : ℕ}
  {o : Endpoint s r R f (k+k) z w L₀ A u}
  {c : ℕ} {γ : Fin c ≃ Option I ⊕ o.b.R}
open Williams.Congruence
open scoped Fin.CommRing Fin.NatCast


omit [Fintype I] [DecidableEq I] in
theorem long_zero (v : Long L₀ ε N) (e : L₀ ∘ σ = L₀)
    {i : I} {j : ℕ} (y : j ≤ N) (t : (series ∘ L₀) i = PowerSeries.X^j) :
    ε (σ.symm i) = 0 := by
  have z : L₀ i = (Polynomial.X:Z)^j :=
    series_injective (by rw [map_pow,series_X];exact t)
  have w : L₀ (σ.symm i) = L₀ i := by simpa using (congrFun e (σ.symm i)).symm
  refine Nat.eq_zero_of_not_pos fun a => ?_
  have h := v _ a
  rw [w,z,Polynomial.natDegree_X_pow] at h
  exact h.not_ge y

theorem paid_return (ctx : Context N h o A u) (t : Assignable N o γ)
    (high : HighChoices N (k+k) L₀ z)
    (a : Admissible L₀ δ) (b : Short L₀ δ N) (e : L₀ ∘ σ = L₀)
    {T : Type} [AddCommGroup T] [Module Z T] {x : Slots I → T}
    (m₀ : Model (refMat L₀ z) x)
    (cost : Represents N (refMat L₀ z) (effect δ σ x) x 0) :
    ∃ u₀, Arrow o.b.graph o.b.graph o.x o.x γ γ u₀ ∧
      Carries N (series ∘ L₀) δ σ.symm o.b o.b γ γ u₀ := by
  obtain ⟨o',q,f,_⟩ := t δ σ a e
  let r : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  have pi : ∀ i, r i ≠ Fintype.card I := fun i => (Fintype.equivFin I i).isLt.ne
  let ι := extend r _ pi
  rw [← f m₀] at cost
  have mod₀ := o.model ctx.ma
  have bill := q.paid ι ctx.size ctx.above o.aug o'.aug o.aug ctx.start mod₀ (o'.model ctx.ma)
    mod₀ o'.same o.same m₀ cost (pay_zero N mod₀ o.aug)
  obtain ⟨p⟩ := ctx.compare o'
  obtain ⟨d,b₀,c₀⟩ := choose_linked ι p ctx.size ctx.above o.aug o'.aug
    mod₀ (o'.model ctx.ma) bill ctx.start o.same o'.same
  obtain ⟨ε,r₀,v,T',ag,mo,x',w'⟩ := high d b₀
  obtain ⟨o'',q',f',send⟩ := t _ σ (a.add b r₀ v e) e
  have v' : Matches d (q'.difference q) := by
    refine ⟨T',ag,mo,x',?_⟩
    rw [subtract_action q' q f' f (w'.spec (k+k)).2.2.1]
    exact w'
  obtain ⟨j,g,y⟩ := c₀ _ o''.same v'
  have mt := j.matched g (by rw [y,map_one])
  let β := (Fintype.equivFin (Option I ⊕ o''.b.R)).symm
  obtain ⟨v₀,ar,v₁⟩ := send β
  obtain ⟨cal⟩ := ctx.calibrate o''
  have rk : Module.rank ℤ M ≤ m := by simpa using ctx.ma.rank
  have : Module.IsTorsionFree ℤ M := ctx.ma.torsionFree
  obtain ⟨v₂,ar₂,v₃⟩ := aligned_at ctx.above ctx.big ctx.four cal o.primitive o''.primitive
    (o.route.model ctx.mb) (o''.route.model ctx.ma) ctx.weights
    (Phase.live ctx.pos o.ready ctx.mb o.route ctx.right ctx.live)
    (Phase.live ctx.pos o''.ready ctx.ma o''.route ctx.left ctx.live) rk mt β γ
  refine ⟨_,ar.join ar₂,?_⟩
  intro l _ y i h
  obtain ⟨p,f₀,f₁⟩ := v₁.follow v₃ l y i h
  rw [Pi.add_apply,Function.comp_apply,long_zero v e y h,add_zero] at f₁
  exact ⟨p,f₀,f₁⟩

end WilliamsSSE.Paper.Decoration
end
