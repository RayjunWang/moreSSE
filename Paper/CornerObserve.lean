import Paper.CornerEntries

/-! # Evaluating the rational products on one ambient nonnegative matrix -/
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

structure Observation (Λ : Subring E) (o : Basis (Fin s) ℚ E) (A : Matrix J J ℕ)
    (φ : E →ₗ[ℚ] Matrix J J ℚ) (α γ : ℕ) : Prop where
  integral : Forms.Integral Λ.toAddSubgroup o
  entries : Entries o φ γ
  time : ∀ i j, A i j ≤ 2^α
  comm : ∀ x, timeOf A*φ x=φ x*timeOf A
  product : ∀ x y, φ (x*y)=φ x*φ y

def Eventually (A : Matrix J J ℕ) (φ : E →ₗ[ℚ] Matrix J J ℚ) (x : E) :=
  ∃ n, Rounding.Good (timeOf A) n (φ x)

def Sees (A : Matrix J J ℕ) (φ : E →ₗ[ℚ] Matrix J J ℚ) (e f : E) (τ : E → S) :=
  ∀ p : Fraction e f, τ p.forward = 0 → Eventually A φ p.forward ∧ Eventually A φ p.back

def delayAt (d s α γ K : ℕ) := Orbit.stop d α (s+(K+γ))

def Both (A : Matrix J J ℕ) (φ : E →ₗ[ℚ] Matrix J J ℚ) (k : ℕ)
    (p : Pair Λ z e f) :=
  Rounding.Good (timeOf A) k (φ p.forward) ∧ Rounding.Good (timeOf A) k (φ p.back)

theorem Observation.delay (w : Observation Λ o A φ α γ) (p : Den Λ o k K x)
    (t : Eventually A φ x) :
    Rounding.Good (timeOf A) (delayAt (Fintype.card J) s α γ K) (φ x) :=
  w.entries.delay w.integral w.time p t

theorem Observation.piece (w : Observation Λ o A φ α γ)
    (p : Sees A φ e f τ) (q : Fraction e f) (small : Small Λ o K τ q) :
    Both A φ (delayAt (Fintype.card J) s α γ K) q := by
  obtain ⟨a,b⟩ := p q small.1
  exact ⟨w.delay small.2.1 a,w.delay small.2.2 b⟩

end WilliamsSSE.Paper.Corner
end
