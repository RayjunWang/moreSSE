import Paper.PaidReturn
import Paper.TagResponse
import Paper.FundGenerators
import Paper.Inert

/-! # Exact finite realization on any calibrated presentation -/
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

open Periods
omit [Fintype I] [DecidableEq I] in
theorem transfer_available {B : Signed.Mat c c} (h₀ : Available N A L₀) (v₀ : Moves A B) :
    Available N B L₀ := by
  intro i
  obtain ⟨b,hb⟩ := h₀ i
  let p := (inspect N v₀ i).perm.symm
  exact ⟨p.toEmbedding.trans b,fun t => hb (p t)⟩

theorem normalized_inert (ctx : Context N h o A u) (t : Assignable N o γ)
    (high : HighChoices N (k+k) L₀ z)
    (a₀ : ∀ i, (fullList L₀ z i).coeff 0 = 0) (spare : ∃ i, L₀ i = 0)
    (fresh : Available N (number o.b.graph γ) L₀) : Inert N o.b.graph o.x γ := by
  have h := ctx.above
  obtain ⟨a,ha⟩ := enumerate_tags fresh (e:=γ) (fun i j e =>
    mark_visit o.ready o.b γ (show i.val+1 < k+k by omega)
      (by rw [Function.comp_apply,e,map_pow,series_X]))
  intro q eq
  obtain ⟨δ,σ,⟨sm,b,r⟩,d⟩ := a.fund a₀ spare q
  let y := canonical (refMat L₀ z)
  have p := (r y).2
  erw [eq,neg_zero] at p
  obtain ⟨v,g,v₁⟩ := paid_return ctx t high sm.bound_ok.1 sm.bound_ok.2 b y (by
    rw [effect,bound_clock sm y]; exact p)
  exact ⟨v,g,response ha (a.reduce d) v₁⟩

theorem original_inert (ctx : Context N h o A u) (t : Assignable N o γ)
    (p : Palette L₀ α β)
    (g : ∀ j : ℕ, N < j → j ≤ k+k → ∃ i, L₀ i = Polynomial.X^j)
    (a₀ : ∀ i, (fullList L₀ z i).coeff 0 = 0) (fresh : Available N A L₀) :
    Inert N A u (Equiv.refl _) := by
  obtain ⟨supply⟩ := supply_of_palette p g z
  have l := high_choices supply a₀ (by have := ctx.above; omega)
  obtain ⟨v₀,q⟩ := from_route o.route (Equiv.refl _) γ
  exact pull q ctx.ma (normalized_inert ctx t l a₀ ⟨p.spare,p.free⟩ (transfer_available fresh v₀))

end WilliamsSSE.Paper.Decoration
end
