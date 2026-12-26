import Paper.ShortStation

/-!
# Marked routes in both directions between the subdivision and the companion
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

theorem Companion.project (e : Companion o P D) (w : Delay.Fits H P) (q : Model P u)
    (p : Valid (castM P)) (a : Cover A (cut D (up o) 0) (depth o) 0) :
    Transport.Access A ((Delay.labels H u ∘ o) ∘ a.loc) P u ∧
    ∃ z : Moves A D,
      Transport.Follows A D ((Delay.labels H u ∘ o) ∘ a.loc) (Delay.labels H u ∘ o) z ∧
      ∀ (d : ℕ) [NeZero d] (x : Point d A), ((z d).functor x).val = a.signal x := by
  have m := e.model w q
  have s : Timed D (Delay.labels H u ∘ o) := Bridge.turn_iff.mp m.kills
  have v := empty_positive o u
  obtain ⟨z,y,k⟩ := a.trace e.ordered e.lower v s
  obtain ⟨t,x,_⟩ := e.lower.restore v
  obtain ⟨j,r,_⟩ := a.lift (Delay.labels H u ∘ o) e.ordered
  have rev := against x r (s.cut_zero v)
  obtain ⟨f,l,g,d₀⟩ := (e.access p w q).marked
  exact ⟨⟨rev.route.model m,p,f,l,y.route.join g,d₀⟩,z,y,k⟩

end WilliamsSSE.Paper.ShortEdges
end
