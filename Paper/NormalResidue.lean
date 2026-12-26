import Paper.NormalRoot

/-!
# The common root and the common positive residue scale
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Normalization
open Williams Williams.Rounding Williams.Crossing Williams.Rounding.Hub
open Marker Estimate Perron Duration Filter Timing
open Williams.PositiveDelay Williams.Components Bridge
open scoped Topology
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {ν ρ R₀ h u b : ℝ} {n m k l j N T : ℕ} {t : Pin I} {q : Pin J}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {P : Matrix (Fin m) (Option I) ℕ} {Q : Matrix (Fin n) (Option J) ℕ}
  {S U : Scalar}

variable {p : Parameters t q m N l j h ν R₀ ρ}
  {X : Twin t q p.n l p.T p.B (2*p.p) (2*p.p) S U} {Y : Equipped X p.c}

theorem Together.root (d : Together T A B p Y) :
    0 < p.r ∧ ∀ x : ℝ, 0 < x →
      (Bridge.value x (center (central t p.n)) = 1 ↔ x = p.r) := by
  have v := d.paired.live.hub
  have a := at_one v p.renew.pole
  refine ⟨p.rad.positive,fun x e => ⟨?_,fun h => h.symm ▸ a⟩⟩
  intro h
  rcases lt_trichotomy x p.r with r|r|r
  · exact False.elim ((center_strict v p.renew.pole e r).ne (h.trans a.symm))
  · exact r
  · exact False.elim ((center_strict v p.renew.pole p.rad.positive r).ne (a.trans h.symm))

theorem residue_scale (p : Parameters t q m N l j h ν R₀ ρ) :
    ∃ κ : ℝ, 0 < κ ∧ p.f = Real.sqrt κ ∧
      ev p.r (divisor p.r * p.w) = κ := by
  have a := p.renew.pole
  exact ⟨p.f*p.f,mul_pos a.pos a.pos,(Real.sqrt_mul_self a.pos.le).symm,a.lead⟩

theorem small_parameter (w : Matched t q h ν R₀ u b j) :
    0 < ν*h ∧ ν*h < 1 := by
  have v := w.source
  have g := zero_lt_one.trans v.growth
  exact ⟨mul_pos g v.start, (mul_lt_mul_of_pos_left v.beyond g).trans v.room⟩

end WilliamsSSE.Paper.Normalization
end
