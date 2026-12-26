import Paper.CornerWait

/-! # The entire nilpotent slice has trivial phase signs -/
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

omit [Algebra ℚ E] in
theorem Colors.zero {τ' σ' : F → S} {x y : F} (t : Colors x y σ' τ') (a : x*x=x) :
    σ' x=0 := by
  let p : Fraction x x := Pair.self _ a (Subring.mem_top _)
  have e : σ' (x*x)=σ' x + σ' x := t.loop p p
  rwa [a,t.twice] at e

theorem Sees.radical {τ' σ' : F → S} (r : Reduction Λ Ω π z h) (O : Object Λ z e)
    (i : ∀ x, x ∈ I ↔ π x=0) (t : Colors (π e) (π f) σ' τ')
    (p : Sees A φ e e (σ' ∘ π)) (j : x ∈ partOf I e) :
    Eventually A φ (e+x) := by
  have a : Arrow e e e := ⟨O.idemp,O.idemp⟩
  have v := a.add j.2
  have l : π (e+x)=π e := by rw [map_add,(i _).mp j.1,add_zero]
  obtain ⟨d,b⟩ := r.back O O v a (by rw [v.dst,l]) (by rw [v.src,l])
  let q : Fraction e e := ⟨e+x,_,v,in_corner v a _,d,b,⟨0,Subring.mem_top _⟩,⟨0,Subring.mem_top _⟩⟩
  exact (p q (show σ' (π (e+x)) = 0 by rw [l,t.zero (by rw [← map_mul,O.idemp])])).1

def elapsed (d s α γ K j β δ : ℕ) :=
  delayAt d s α γ (β+δ+1) + (j+1)*delayAt d s α γ K

def elapsedBits (d s α γ K j β δ : ℕ) :=
  Orbit.polynomial d α (s+(β+δ+1+γ)) + ((j+0+1) + Orbit.polynomial d α (s+(K+γ))) + 1

theorem elapsed_bits (d s α γ K β δ : ℕ) (p : Forms.Fits j a) :
    Forms.Fits (elapsed d s α γ K j β δ) (elapsedBits d s α γ K a β δ) :=
  (Orbit.stop_bits d α _).add ((p.add Forms.oneBit).mul (Orbit.stop_bits d α _))

end WilliamsSSE.Paper.Corner
end
