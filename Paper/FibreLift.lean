import Paper.FibreGroup

/-! # Lifting equal Steinberg reductions to a simultaneous word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

/-- The chosen section of the coefficient surjection is a function.
Its additive and multiplicative defects vanish in the quotient. -/
theorem factor (onto : Function.Surjective φ) :
    ∃ f : St S →* St R ⧸ fibre φ, f.comp (push φ) = modFibre φ := by
  obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice onto
  let X : Roots S (St R ⧸ fibre φ) := {
    x := fun i j a => modFibre φ (root i j (σ a))
    add := by
      intro i j ij a b
      have e : root i j (σ a + σ b) = root i j (σ a) * root i j (σ b) :=
        (family R).add ij _ _
      rw [mod_equal φ i j (show φ (σ (a+b)) = φ (σ a + σ b) by rw [hσ,map_add,hσ,hσ]),
        e, map_mul]
    apart := by
      intro i j k l ij kl il jk a b
      exact ((family R).apart ij kl il jk (σ a) (σ b)).map (modFibre φ)
    chain := by
      intro i j k ij jk ik a b
      have e : root i j (σ a) * root j k (σ b) =
          root i k (σ a * σ b) * (root j k (σ b) * root i j (σ a)) :=
        (family R).chain ij jk ik _ _
      rw [mod_equal φ i k (show φ (σ (a*b)) = φ (σ a * σ b) by rw [hσ,map_mul,hσ,hσ]),
        ← map_mul, e, map_mul, map_mul] }
  have d : ∀ i a, X.x i i a = 1 := by
    intro i a
    change modFibre φ (root i i (σ a)) = 1
    rw [Stable.diag, map_one]
  refine ⟨Stable.lift X d, ?_⟩
  apply Stable.ext
  intro i j x
  rw [MonoidHom.comp_apply, push_root, lift_root]
  exact mod_equal φ i j (hσ _)

theorem lift_unit (onto : Function.Surjective φ) {z : St R}
    (h : push φ z = 1) : ∃ w, push (fst φ) w = z ∧ push (snd φ) w = 1 := by
  obtain ⟨f,hf⟩ := factor φ onto
  apply (mem_fibre φ).mp
  apply (mod_zero φ).mp
  rw [← hf, MonoidHom.comp_apply, h, map_one]

/-- A pair of equal reductions lifts as a single word over the fibre square. -/
theorem lift_pair (onto : Function.Surjective φ) {z u : St R}
    (h : push φ z = push φ u) : ∃ w, push (fst φ) w = z ∧ push (snd φ) w = u := by
  have e : push φ (z*u⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨w, hw, hu⟩ := lift_unit φ onto e
  refine ⟨w * push (diagMap φ) u, ?_, ?_⟩
  · rw [map_mul, hw, diag_first, inv_mul_cancel_right]
  · rw [map_mul, hu, diag_second, one_mul]

end WilliamsSSE.Paper.Fibre
end
