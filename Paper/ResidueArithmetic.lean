import Paper.ResidueNeeded

/-! # Prime divisors of the multiplier of a proposed uniform modulus -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem factorial (pp : p.Prime) (v : n < p) : ¬p ∣ n.factorial := by
  induction n with
  | zero => simpa using pp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ,pp.dvd_mul]
    exact fun z => (Nat.not_le.mpr v) (Nat.le_of_dvd (by omega) (z.resolve_right (ih (by omega))))

theorem binomial (pp : p.Prime) (f : p ∣ m) (g : 0 < m) (v : n < p) :
    ¬p ∣ (m-1).choose n := by
  have h := Nat.le_of_dvd g f
  induction n with
  | zero => simpa using pp.not_dvd_one
  | succ n ih =>
    intro e
    have y := dvd_mul_of_dvd_left e (n+1)
    rw [Nat.choose_succ_right_eq,pp.dvd_mul] at y
    have d := y.resolve_left (ih (by omega))
    have z := Nat.dvd_sub f d
    rw [show m-(m-1-n)=n+1 by omega] at z
    exact (not_le.mpr v) (Nat.le_of_dvd (by omega) z)

theorem extra_needed (pp : p.Prime) (f : p ∣ d) (u : 0 < d) (v : 0 < q)
    (h : d ∣ ((d*q)*(p-1).factorial).choose p) : p ∣ q := by
  let m := (d*q)*(p-1).factorial
  have g : 0 < m := Nat.mul_pos (Nat.mul_pos u v) (Nat.factorial_pos _)
  have b := binomial pp (show p ∣ m from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left f _) _)
    g (show p-1 < p from Nat.sub_lt pp.pos (by decide))
  have t := Nat.mul_dvd_mul_right h p
  have s := Nat.add_one_mul_choose_eq (m-1) (p-1)
  rw [Nat.sub_add_cancel g,Nat.sub_add_cancel pp.pos] at s
  change d*p ∣ m.choose p * p at t
  rw [← s] at t
  rw [show m=d*(q*(p-1).factorial) by unfold m;ring] at t b
  rw [Nat.mul_assoc d (q * _)] at t
  have a := Nat.dvd_of_mul_dvd_mul_left u t
  exact (pp.dvd_mul.mp ((pp.dvd_mul.mp a).resolve_right b)).resolve_right
    (factorial pp (Nat.sub_lt pp.pos (by decide)))

end WilliamsSSE.Paper.Residues
end
