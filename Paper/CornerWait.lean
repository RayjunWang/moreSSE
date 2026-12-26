import Paper.CornerObserve

/-! # Adding uniform orbit delays forwards and backwards -/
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

theorem Observation.compose (w : Observation Λ o A φ α γ)
    (p : Rounding.Good (timeOf A) k (φ x)) (q : Rounding.Good (timeOf A) j (φ y)) :
    Rounding.Good (timeOf A) (k+j) (φ (x*y)) := by
  rw [w.product]
  exact p.comp (w.comm x) q

theorem Observation.wait (w : Observation Λ o A φ α γ)
    (p : Sees A φ e e σ) (q : Sees A φ e f τ) {v : Fraction e f}
    (h : Pieces (Small Λ o K σ) (Small Λ o K τ) j v) :
    Both A φ ((j+1)*delayAt (Fintype.card J) s α γ K) v := by
  let d := delayAt (Fintype.card J) s α γ K
  induction h with
  | last a => rw [Nat.one_mul];exact w.piece q _ a
  | @first v y j a _ ih =>
    obtain ⟨u,t⟩ := w.piece p _ a
    rw [Nat.succ_mul]
    refine ⟨?_,w.compose ih.2 t⟩
    rw [Nat.add_comm]
    exact w.compose u ih.1

theorem Rounded.delay (w : Observation Λ o A φ α γ)
    (u : e ∈ Λ) (l : limited o B e) (r : Forms.Fits B β) (t : Forms.Fits M δ)
    (p : ∀ y ∈ partOf I e, Eventually A φ (e+y)) (q : Rounded Λ o I e M x) :
    Rounding.Good (timeOf A) (delayAt (Fintype.card J) s α γ (β+δ+1)) (φ (e+x)) := by
  let d := delayAt (Fintype.card J) s α γ (β+δ+1)
  apply q (fun y => Rounding.Good (timeOf A) d (φ (e+y)))
  · intro i j v z c h k
    have rw' : e+((1-c) • i+c • j)=(1-c) • (e+i)+c • (e+j) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul]
    rw [rw',map_add,map_smul,map_smul]
    exact Rounding.convex _ _ _ _ v z _ h k
  intro y a
  exact w.delay (Den.single (Λ.add_mem u a.2.1) (l.add a.2.2) (r.add t)) (p _ a.1)

end WilliamsSSE.Paper.Corner
end
