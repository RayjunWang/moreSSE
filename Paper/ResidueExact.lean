import Paper.ResidueArithmetic

/-! # Necessity and sufficiency of d times its squarefree radical -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem radical_of_all (v : ∀ p ∈ d.primeFactors, p ∣ q) : radical d ∣ q := by
  by_cases z : q=0
  · rw [z];exact dvd_zero _
  have e : d.primeFactors ⊆ q.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,v _ hp,z⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ _ e).trans (radical_dvd q)

theorem Terminal.necessary (u : Terminal j q) (g : 0 < j) : bound (j+1) ∣ q := by
  obtain ⟨b,rfl⟩ := u.base g
  by_cases e : b=0
  · simp [e]
  apply Nat.mul_dvd_mul_left
  apply radical_of_all
  intro p hp
  obtain ⟨pp,f,_⟩ := Nat.mem_primeFactors.mp hp
  have t : p ≤ (j+1)*b*(p-1).factorial := by
    apply (Nat.le_of_dvd (Nat.succ_pos j) f).trans
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e)).trans
      (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  obtain ⟨r,hr⟩ := f
  have rpos : 0 < r := Nat.pos_of_ne_zero (fun y => by rw [y,mul_zero] at hr;omega)
  apply extra_needed pp (show p ∣ j+1 from ⟨r,hr⟩) (by omega) (Nat.pos_of_ne_zero e)
  exact u.forces g rpos pp.pos ((Nat.mul_comm _ _).trans hr.symm) t

theorem exact_modulus {i : Fin N} (h : 0 < N) (g : 0 < i.val) :
    Uniform h i q ↔ bound (i.val+1) ∣ q :=
  ⟨fun u => u.terminal.necessary g,uniform h i⟩

end WilliamsSSE.Paper.Residues
end
