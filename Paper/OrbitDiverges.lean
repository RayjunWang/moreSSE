import Paper.OrbitInspect

/-! # Positive limits of eventually nondecreasing observations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
variable {f : ℕ → ℝ}


/-- The positive half-line of extended limits, with the point at infinity included. -/
def PositiveLimit (f : ℕ → ℝ) : Prop :=
  Tendsto f atTop atTop ∨ ∃ b : ℝ, 0 < b ∧ Tendsto f atTop (𝓝 b)

theorem Rising.infinite (t : Rising f N) (u : ¬ ∃ b, ∀ i ≥ N, f i ≤ b) :
    Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro b
  push Not at u
  obtain ⟨i,e,h⟩ := u b
  exact (eventually_ge_atTop i).mono (fun _ j => h.le.trans (t.mono e j))

theorem Rising.positive_iff (t : Rising f N) :
    PositiveLimit f ↔ ∃ i ≥ N, 0 < f i := by
  constructor
  · intro a
    have w : ∀ᶠ i in atTop, 0 < f i := by
      rcases a with h|⟨b,e,h⟩
      · exact h.eventually (eventually_gt_atTop 0)
      exact h.eventually (lt_mem_nhds e)
    exact ((eventually_ge_atTop N).and w).exists
  rintro ⟨i,e,h⟩
  by_cases q : ∃ b, ∀ j ≥ N, f j ≤ b
  · obtain ⟨b,s⟩ := q
    let z := (∑' j, diff f j) + complexify f 0
    have v : Tendsto f atTop (𝓝 z.re) := by
      have w := Complex.continuous_re.continuousAt.tendsto.comp (tends (bounded_sums t s))
      simpa only [z,Function.comp_def,complexify,Complex.ofReal_re] using w
    exact .inr ⟨_,h.trans_le (dominated t v e),v⟩
  exact .inl (t.infinite q)

theorem Least.diverges (z : Least (diff f) c) (t : Rising f N)
    (a : ¬ Test (companion (diff f) k)) : Tendsto f atTop atTop := by
  apply t.infinite
  rintro ⟨_,b⟩
  exact a (z.vanishes (bounded_sums t b).tendsto_atTop_zero).test

end WilliamsSSE.Paper.Orbit
end
