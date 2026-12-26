import Paper.RegisterBasis

/-! # Space bound for every entry of the triangular matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}
open Matrix Minors MinorWeights
variable {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ} {c : X → ℕ}
  {u : ∀ x, Fin (n x) → Fin (m x)}

theorem Entries.triangular (p : Entries Γ A) (q : Can Γ m) (h : Short Γ n)
    (b : Can Γ d) (s : Can Γ c) (w : ∀ x, d x≠0) (l : PositionsOf Γ u)
    (t : ∀ x, HasScalar (A x) (u x) ((d x)^(c x))) :
    Entries Γ fun x => triangularValue (A x) (u x) (d x^c x) := by
  intro Y Δ v i j y z
  have k := p.pull v
  have g := q.pull v
  have r (a) : 0<m (v a) := Fin.pos (u (v a) (j a))
  have r₀ := z.can
  have r₁ := r₀.add (.lit 1)
  have v₀ := (h.pull v).mono (b:=fun a => (j a).val) fun a => (j a).isLt.le
  have v₁ := (h.pull v).mono (b:=fun a => (j a).val+1) fun a => (j a).isLt
  have den := k.gcd (u:=fun a => u (v a)) g r r₀ v₀ (fun a => (j a).isLt.le)
    (b.pull v) (s.pull v) (fun a => w _) (fun a => t _)
  have m₀ := k.family g r r₁ v₁ (fun a => (j a).isLt)
  let W (a : Y) := u (v a) ∘ Fin.castLE (show (j a).val+1≤n (v a) from (j a).isLt)
  have d₀ : PositionsOf Δ W := by
    intro Z Θ o x a
    exact l (v.comp o) (i:=fun y => Fin.castLE (j (o y)).isLt (x y)) a
  refine m₀.evaluate (k.candidates (h.pull v) g r den z y)
    (a₀:=W)
    (fun a => ⟨pow_ne_zero _ (pow_ne_zero _ (w _)),scalar_minor (t _) (j a).isLt⟩)
    (((b.pull v).read.pow (s.pull v)).pow r₁) (b.pull v) ?_ ?_
  · intro a
    rw [← pow_mul]
    exact Supported.power (w _)
  exact k.candidate (h.pull v) d₀ den z y

end WilliamsSSE.Paper.Machine
end
