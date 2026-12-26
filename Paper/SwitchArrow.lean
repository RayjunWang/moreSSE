import Paper.InducedArrow
import Paper.MovingName

/-!
# Simultaneous action of a switch

A single witness carries both the polynomial formula on generators and
the named short cycles with the displacement at the switch.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
open Subdivision Periods Orbits
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {n m k N j : ℕ} [NeZero j] {r R f : ℝ}
  {L : I → S} {d e : J → ℕ} {s : Estimate.Scale} {z w : S}
  {U V : HubMatrix I}
open scoped Fin.CommRing Fin.NatCast

open Bridge Action Williams.PositiveDelay
variable {M : Type} [AddCommGroup M] [Module Z M]
  {q q' : Board I} {z₀ : Z} {δ : I → ℕ}

theorem switch_arrow
    (cut : Cut p L d e) (src : ∀ l, δ (p.src l) = d l)
    (rest : ∀ i, (∀ l, i ≠ p.src l) → δ i = 0)
    (early : N < k)
    (a₀ : Phase.Ready s r R f k (series z₀) w L q.D q.entrance q.exit)
    (h : Change k z₀ q' q (p.undo d e Polynomial.X) (p.shift e d Polynomial.X)ᵀ)
    (r : q'.Primitive z₀)
    (s₀ : TwoCuts N p d e (q.graph z₀) (q'.graph z₀) (p.shift d e X) (p.shift e d X)ᵀ)
    (a : Expansion (code (q.graph z₀))) (b : Expansion (code (q'.graph z₀)))
    {x : (Option I ⊕ a.R) → M} (dx : Model (Bridge.turn (ints a.graph)) x)
    (α : Fin m ≃ Option I ⊕ a.R) (β : Fin n ≃ Option I ⊕ b.R) :
    ∃ y u, Arrow a.graph b.graph x y α β u ∧
      coreNames y = Marks.cols (coreNames x) (left (p.undo d e Polynomial.X) h.col) ∧
      Carries N L δ p.switch a b α β u := by
  obtain ⟨W,R,T,U,V,edges,l₀,r₀,lt,_⟩ := s₀
  obtain ⟨t⟩ := nonempty_code l₀.valid.2
  let γ := (Fintype.equivFin (Option I ⊕ t.R)).symm
  obtain ⟨u,f,c⟩ := (l₀.left.1.realize a t).choose α γ
  obtain ⟨v,g,b'⟩ := (r₀.left.1.realize t b).choose γ β
  have y := f.join g
  rw [lt] at y
  have inv : p.shift d e X * castM (p.undo d e Polynomial.X) = 1 := by
    rw [← p.cast_shift,← cast_mul,p.shift_undo,cast_one]
  obtain ⟨z,w,t₀⟩ := induced_change h r b a dx (y.back (Bridge.finite _) inv)
  exact ⟨z,_,w,t₀,moving_name cut src rest early a₀ l₀.valid.2 edges a t b α γ β c b'⟩

end WilliamsSSE.Paper.Decoration
end
