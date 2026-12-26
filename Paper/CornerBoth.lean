import Paper.CornerExposure

/-! # A two-sided uniform nonnegative delay for the prescribed witness -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {a b d ℓ α β γ : ℕ}
open Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {φ : E →ₗ[ℚ] Matrix J J ℚ} {M K R : ℕ}
variable {S : Type} [AddCommGroup S] {σ τ : E → S} {δ : ℕ}

theorem Factored.both (w : Observation Λ o A φ α γ)
    (p : Sees A φ e e σ) (q : Sees A φ e f τ)
    (v : ∀ x ∈ partOf I e, Eventually A φ (e+x))
    (O : Object Λ z e) (l : limited o B e) (r : Forms.Fits B β) (t : Forms.Fits M δ)
    {y : Pair Λ z e f} (h : Factored o I σ τ j k K M y) :
    Both A φ (elapsed (Fintype.card J) s α γ K j β δ) y := by
  obtain ⟨_,z,g,u₁,u₂⟩ := h
  obtain ⟨j₁,j₂⟩ := w.wait p q g
  have c := u₁.delay w O.mem l r t v
  have d := u₂.delay w O.mem l r t v
  rw [add_sub_cancel] at c d
  have a := w.compose c j₁
  have b := w.compose j₂ d
  rw [(gap_eq y z).1] at a
  rw [(gap_eq y z).2,Nat.add_comm] at b
  exact ⟨a,b⟩

end WilliamsSSE.Paper.Corner
end
