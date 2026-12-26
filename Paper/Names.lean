import Paper.CycleName

/-! # Marked orbits with a specified time displacement -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset
open Subdivision Periods Orbits
variable {I J : Type}
variable {p : Matching I J} {n m k N j : ℕ} [NeZero j] {r R f : ℝ}
  {L : I → S} {d e : J → ℕ} {s : Estimate.Scale} {z w : S}
  {U V : HubMatrix I}
open scoped Fin.CommRing Fin.NatCast

variable {G H T : ℕ → Matrix (Option I) (Option I) ℕ}
  {a : Expansion G} {b : Expansion H} {c : Expansion T}
  {α : Fin m ≃ Option I ⊕ a.R} {β : Fin n ≃ Option I ⊕ b.R} {r₀ : ℕ}
  {γ : Fin r₀ ≃ Option I ⊕ c.R}
  {u : Moves (number a.graph α) (number b.graph β)}
  {v : Moves (number b.graph β) (number c.graph γ)}
  {δ : I → ℕ} {σ : I → I}

def Carries (N : ℕ) (L : I → S) (δ : I → ℕ) (σ : I → I)
    (a : Expansion G) (b : Expansion H) (α : Fin m ≃ Option I ⊕ a.R)
    (β : Fin n ≃ Option I ⊕ b.R)
    (u : Moves (number a.graph α) (number b.graph β)) :=
  ∀ (j : ℕ) [NeZero j], j ≤ N → ∀ i, L i = X^j →
    ∃ x : Exact j (number a.graph α), site α x.val 0 = .inl (some i) ∧
      site β ((u j).functor x.val) (δ i : Fin j) = .inl (some (σ i))

theorem hidden_eq (p : Matching I J) {i : I} (h : ¬ ∃ a, i = p.aux a) :
    hidden p (some i) = some i := by simp [hidden,h]

theorem visible {K : Type} {w : Option I ⊕ K} {i : I}
    (h : paint (hidden p) none K w = some i) : w = .inl (some i) := by
  rcases w with (_|b)|a
  · contradiction
  · rw [paint_left,hidden] at h
    split at h
    · contradiction
    · exact congrArg Sum.inl h
  · contradiction

theorem seen (h : Observes N (paint (hidden p) none a.R) (paint (hidden p) none b.R)
    α β u) (q : j ≤ N) (x : Point j (number a.graph α)) (l : Fin j)
    {i : I} (t : ¬ ∃ a, i = p.aux a) (s : site α x l = .inl (some i)) :
    site β ((u j).functor x) l = .inl (some i) := by
  apply visible (p:=p)
  rw [← h j q x l,s,paint_left,hidden_eq p t]

theorem observes_all (h : Observes N (paint id none a.R) (paint id none b.R)
    α β u) (q : j ≤ N) (x : Point j (number a.graph α)) (l : Fin j)
    {i : I} (s : site α x l = .inl (some i)) :
    site β ((u j).functor x) l = .inl (some i) := by
  have w := h j q x l
  rw [s,paint_left,id_eq] at w
  generalize site β _ l = v at w ⊢
  cases v with
  | inl y => exact congrArg Sum.inl w.symm
  | inr => contradiction

theorem inverse_composite (u : Moves (number a.graph α) (number b.graph β))
    (v : Moves (number b.graph β) (number c.graph γ)) :
    inverse (thenMove u v) = thenMove (inverse v) (inverse u) := by
  apply move_ext;intros;rfl

theorem Carries.follow (h : Carries N L δ σ a b α β u)
    (t : Observes N (paint id none b.R) (paint id none c.R) β γ v) :
    Carries N L δ σ a c α γ (thenMove u v) := by
  intro j _ q i g
  obtain ⟨x,r,y⟩ := h j q i g
  exact ⟨x,r,observes_all t q _ _ y⟩

end WilliamsSSE.Paper.Decoration
end
