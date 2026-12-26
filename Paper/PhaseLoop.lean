import Paper.PhaseParity

/-! # Reduction of positivity of both directions to the forward loop test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}
open Module
variable [Algebra ℚ E] {s a b : ℕ} {o : Basis (Fin s) ℚ E}
  {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {m : P → E → ℝ} {v : P → F → ℝ}

structure Detects (A : Matrix J J ℕ) (ψ : E →ₗ[ℚ] Matrix J J ℚ)
    (e : E) (m : P → E → ℝ) : Prop where
  char : ∀ i, Character e (m i)
  positive : ∀ x, Arrow e e x → (∀ i, 0 < m i x) → Eventually A ψ x

theorem Detects.loop (l : Detects A ψ e m)
    (k : ∀ i x, Arrow e e x → v i (π x)=m i x) :
    Sees A ψ e e (vector v ∘ π) := by
  intro p u
  have f (i : P) : 0 < m i p.forward := by
    rw [← k i _ p.src]
    exact (bit_zero _).mp (congrFun u i)
  refine ⟨l.positive _ p.src f,l.positive _ p.dst (fun i => ?_)⟩
  have g : m i p.forward*m i p.back=1 := by
    rw [← (l.char i).mul p.src p.dst,p.left,(l.char i).unit]
  exact pos_of_mul_pos_right (g.symm ▸ zero_lt_one : 0 < m i p.forward*m i p.back) (f i).le

theorem by_reference (l : Sees A ψ e e (vector v ∘ π))
    (t : Observation Λ o A ψ a b) (p : Pair Λ z e f)
    (u : Eventually A ψ p.forward) (w : Eventually A ψ p.back) :
    Sees A ψ e f ((fun y => vector v (y*π p.back)) ∘ π) := by
  intro q r
  have i : (vector v ∘ π) (gap q p.forget).forward=0 := by
    change vector v (π (q.forward*p.back))=0
    rw [map_mul];exact r
  obtain ⟨⟨j,h⟩,⟨k,g⟩⟩ := l _ i
  obtain ⟨n,d⟩ := u
  obtain ⟨n',d'⟩ := w
  have x := t.compose h d
  have y := t.compose d' g
  change Rounding.Good _ _ (ψ ((gap q p.forget).forward*p.forget.forward)) at x
  change Rounding.Good _ _ (ψ (p.forget.back*(gap q p.forget).back)) at y
  rw [(gap_eq q p.forget).1] at x
  rw [(gap_eq q p.forget).2] at y
  exact ⟨⟨_,x⟩,⟨_,y⟩⟩

end WilliamsSSE.Paper.PhaseColor
end
