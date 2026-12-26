import Paper.CornerQuantitative
import Paper.RoundDelay

/-! # Convex bounds in a nilpotent corner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

def Blend (U : E → Prop) (x : E) :=
  ∀ Q, Rounding.Between Q → (∀ y, U y → Q y) → Q x

theorem Blend.here {U : E → Prop} (t : U x) : Blend U x := fun _ _ q => q x t

theorem Blend.mix {U : E → Prop} (a : Blend U x) (b : Blend U y)
    {c : ℚ} (p : 0≤c) (q : c≤1) : Blend U ((1-c) • x+c • y) :=
  fun Q f h => f x y (a Q f h) (b Q f h) c p q

theorem Blend.map {U V : E → Prop} (a : Blend U x) (f : E →ₗ[ℚ] E)
    (q : ∀ i, U i → V (f i)) : Blend V (f x) := by
  intro Q t p
  apply a (fun i => Q (f i))
  · intro i j hi hj c l r
    rw [map_add,map_smul,map_smul]
    exact t _ _ hi hj _ l r
  exact fun i h => p _ (q i h)

theorem Blend.two {U V W : E → Prop} (a : Blend U x) (b : Blend V y)
    (f : E → E → E) (p : ∀ i j k, ∀ c : ℚ, f ((1-c) • i+c • j) k =
      (1-c) • f i k + c • f j k)
    (q : ∀ i j k, ∀ c : ℚ, f i ((1-c) • j+c • k) =
      (1-c) • f i j + c • f i k)
    (e : ∀ i, U i → ∀ j, V j → W (f i j)) : Blend W (f x y) := by
  intro Q t s
  apply a (fun i => Q (f i y))
  · intro i j hi hj c l r
    rw [p]
    exact t _ _ hi hj _ l r
  intro i hi
  apply b (fun j => Q (f i j))
  · intro j k hj hk c l r
    rw [q]
    exact t _ _ hj hk _ l r
  exact fun j hj => s _ (e i hi j hj)

def Box (Λ : Subring E) (o : Basis (Fin s) ℚ E) (I : Ideal E) (e : E) (H : ℕ) (x : E) :=
  x ∈ partOf I e ∧ x ∈ Λ ∧ limited o H x

abbrev Rounded (Λ : Subring E) (o : Basis (Fin s) ℚ E) (I : Ideal E) (e : E) (H : ℕ) :=
  Blend (Box Λ o I e H)

end WilliamsSSE.Paper.Corner
end
