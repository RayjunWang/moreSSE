import Paper.TransferExact

/-! # Descent of the polynomial comparison to the prescribed action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Boundary
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence
open Williams.Congruence.Character Williams.Congruence.Slots
open Matrix Polynomial
variable {q k n : ℕ} {l : Fin n ↪ ℕ}
  {z w u v : St (Polynomial ℤ)}
  {A B C D : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
local notation "P" => Polynomial ℤ

variable {N₀ N₁ : Matrix (Fin n) (Fin n) P} {Z₀ Z₁ : St (RingAt q)}

/-- The normalizers have a common action outside the marked block.
Both pairs are allowed to have arbitrary stable lifts. -/
theorem invariant (h : 0 < q)
    (h₀ : Preserves l Z₀ ((Truncation.reduce q).mapMatrix N₀)) (h₁ : Preserves l Z₁ ((Truncation.reduce q).mapMatrix N₁))
    (outside : ∀ i, (∀ j, l j ≠ i) → ∀ f, project Z₀ f i = project Z₁ f i)
    (hn : N₁.det ≠ 0)
    (hz : Displays l z A) (hw : Displays l w B) (hu : Displays l u C) (hv : Displays l v D)
    (r : A*N₀ = N₁*B) (s : C*N₀ = N₁*D)
    (same : ∀ j, ∃ y, (C-A).col j = N₁ *ᵥ y) :
    Character.omega (Truncation.reduce q) (aug h) Z₀ Z₁ u v = Character.omega (Truncation.reduce q) (aug h) Z₀ Z₁ z w := by
  exact Character.invariant (Truncation.reduce q) (PolynomialCase.onto q) (aug h)
    (Detection.constant h) h₀ h₁ outside hn
    (Transfer.change_ring (Truncation.reduce q) hz).1
    (Transfer.change_ring (Truncation.reduce q) hu).1 hz hw hu hv r s same

theorem equal (h : 0 < q) (p : Displays l z A) (r : Displays l w A) :
    strip (aug h) (push (Truncation.reduce q) z) =
      strip (aug h) (push (Truncation.reduce q) w) := by
  have hz : project (z*w⁻¹) = 1 := by rw [map_mul,map_inv,p.project_eq r,mul_inv_cancel]
  have e := Detection.constant h _ hz
  have t := kernel_any (Truncation.reduce q) hz
  rw [← one_mul (strip _ (push _ w)),← e,← strip_mul _ _ _ t,← map_mul,inv_mul_cancel_right]

end WilliamsSSE.Paper.Boundary
end
