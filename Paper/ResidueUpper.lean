import Paper.ResiduePerturb

/-! # A universal modulus for each cyclic component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def radical (d : ℕ) := ∏ p ∈ d.primeFactors, p

def bound (d : ℕ) := d * radical d

theorem radical_dvd (d : ℕ) : radical d ∣ d := Nat.prod_primeFactors_dvd d

theorem Multiple.component {v : SG.Vector N} (u : Multiple q v)
    (i : Fin N) (g : q ∣ i.val+1) : q ∣ (v i).val := by
  obtain ⟨w,rfl⟩ := u
  rw [Pi.smul_apply,nsmul_eq_mul,Fin.val_mul,Nat.dvd_mod_iff g,Fin.val_natCast]
  exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff g).mpr (dvd_refl q)) _

theorem extra (a : p.Prime) (u : p^k ∣ d) (e : 0 < k) (f : 0 < d) :
    p^(k+1) ∣ bound d := by
  have pd : p ∣ d := (dvd_pow_self p e.ne').trans u
  have v : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨a,pd,f.ne'⟩
  rw [pow_succ]
  exact Nat.mul_dvd_mul u (Finset.dvd_prod_of_mem id v)

theorem upper (i : Fin N) (g : Permitted h x y) (v : Permitted h z t)
    (u : (bound (i.val+1):RingAt N) ∣ z-x)
    (w : (bound (i.val+1):RingAt N) ∣ t-y) : digit h z t i = digit h x y i := by
  have c : i.val+1 ∣ ((digit h z t - digit h x y) i).val := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k pp e
    by_cases z' : k=0
    · simp [z']
    have b : (p:RingAt N)^(k+1) ∣ (bound (i.val+1):RingAt N) := by
      rw [← Nat.cast_pow]
      exact map_dvd (Nat.castRingHom _) (extra pp e (Nat.pos_of_ne_zero z') (by omega))
    exact (perturb g v pp.pos (b.trans u) (b.trans w)).component i e
  rw [← Fin.natCast_eq_zero,Fin.cast_val_eq_self,Pi.sub_apply,sub_eq_zero] at c
  exact c

def Uniform (h : 0 < N) (i : Fin N) (q : ℕ) :=
  ∀ {x y z t : RingAt N}, Permitted h x y → Permitted h z t →
    (q:RingAt N) ∣ z-x → (q:RingAt N) ∣ t-y → digit h z t i = digit h x y i

theorem uniform (h : 0 < N) (i : Fin N) (e : bound (i.val+1) ∣ q) :
    Uniform h i q := by
  have b : (bound (i.val+1):RingAt N) ∣ (q:RingAt N) := map_dvd (Nat.castRingHom _) e
  intro _ _ _ _ a t u v
  exact upper i a t (b.trans u) (b.trans v)

end WilliamsSSE.Paper.Residues
end
