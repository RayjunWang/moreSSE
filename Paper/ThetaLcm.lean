import Paper.ThetaPower

/-! # Coefficientwise divisibility and the least common multiple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

def common (N : ℕ) := (Finset.Icc 1 N).lcm id

theorem multiple (N : ℕ) : Multiple N (common N) :=
  fun _ h b => Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨h,b⟩)

theorem coefficientwise (f : Z) (c : ℕ) :
    (∀ i : ℕ, 0 < i → (c : ℤ) ∣ f.coeff i) → f.coeff 0 = 1 →
      ∃ g : Z, f = 1 + (c:Z)*g := by
  intro b q
  have d : C (c : ℤ) ∣ f-1 := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub,coeff_one]
    by_cases h : i = 0
    · subst i
      simp [q]
    rw [if_neg h,sub_zero]
    exact b i (Nat.pos_of_ne_zero h)
  rw [map_natCast] at d
  obtain ⟨g,e⟩ := d
  exact ⟨g,by rw [← e];abel⟩

theorem lcm_zero (hn : 0 < N) (z : relativeGroup N hn) :
    sigma hn (common N) z = 1 := by
  exact Subtype.ext (kills hn (multiple N) z.property)

theorem lcm_character (hn : 0 < N) (q : f.coeff 0 = 1)
    (h : ∀ i : ℕ, 0 < i → (common N : ℤ) ∣ f.coeff i)
    (e : Invertible (substY (common N) f) u) :
    theta N ((value_at_zero (common N) f).trans q) u = 0 := by
  obtain ⟨g,b⟩ := coefficientwise f (common N) h q
  exact scalar hn (multiple N) q b (chart ((value_at_zero (common N) f).trans q)).model e.bijective

end WilliamsSSE.Paper.Theta
end
