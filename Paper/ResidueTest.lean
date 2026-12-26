import Paper.ResidueTop

/-! # Test any proposed modulus at the single terminal level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def Terminal (j q : ℕ) := ∀ x : RingAt (j+1), (q:RingAt (j+1)) ∣ x →
    digit (Nat.succ_pos j) x (tau (j+1)) (last j) = 0

theorem Uniform.terminal {i : Fin N} (g : Uniform h i q) : Terminal i.val q := by
  rintro x ⟨y,rfl⟩
  obtain ⟨f,rfl⟩ := (show Function.Surjective (reduce (i.val+1)) from
    Ideal.Quotient.mk_surjective) y
  let z := (q:RingAt N)*reduce N f
  have r := g (tau_good h 0) (tau_good h z)
    (by rw [sub_zero];exact dvd_mul_right _ _) (by simp)
  rw [digit_zero,at_tau] at r
  unfold z at r
  rw [map_mul,map_natCast,downgrade_reduce] at r
  exact r

theorem Terminal.base (u : Terminal j q) (g : 0 < j) : j+1 ∣ q := by
  have v := u _ (dvd_mul_right _ (tau (j+1)^j))
  rw [top g] at v
  exact Fin.natCast_eq_zero.mp v

end WilliamsSSE.Paper.Residues
end
