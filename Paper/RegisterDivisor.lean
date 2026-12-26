import Paper.RegisterPrimeProd

/-! # Recovering a divisor from queries about prime powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

theorem power_formula {b a : ℕ} (u : b ∣ a) (w : a ≠ 0) :
    ∏ p ∈ a.primeFactors, p^b.factorization p=b := by
  have h : b≠0 := ne_zero_of_dvd_ne_zero w u
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization h).symm
  symm
  apply prod_subset (Nat.primeFactors_mono u w)
  intro i t k
  have e : ¬i ∣ b := fun q => k (Nat.mem_primeFactors.mpr
    ⟨(Nat.mem_primeFactors.mp t).1,q,h⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd e,pow_zero]

theorem Read.fromPowers (r : Read Γ a) (p : Can Γ d)
    (v : ∀ x, Supported (a x) (d x)) (w : ∀ x, a x ≠ 0) (e : ∀ x, b x ∣ a x)
    (h : ∀ {Y : Type} {Δ : View Y} (u : Query Δ Γ) {z : Y → ℕ},
      Read Δ z → Test Δ (fun y => z y ∣ b (u y))) : Read Γ b := by
  refine (r.primeProd (f:=fun x i => i^(b x).factorization i) p v ?_).congr
    fun x => power_formula (e x) (w x)
  intro Y Δ u f k l
  have g (y) := (Nat.mem_primeFactors.mp (l y)).1
  have z (y) : b (u y) ≠ 0 := ne_zero_of_dvd_ne_zero (w _) (e _)
  apply k.read.pow
  refine (r.levels.pull u).cut (fun y => ?_) ?_
  · have o : b (u y) ≤ a (u y) := Nat.le_of_dvd (Nat.pos_of_ne_zero (w _)) (e _)
    exact (exponent_lt (Nat.pos_of_ne_zero (z y)) (g y)).le.trans
      (Nat.clog_mono_right 2 (Nat.add_le_add_right o 1))
  intro Z Θ q i c _
  exact (h (u.comp q) ((k.pull q).read.pow c)).congr fun x =>
    (g (q x)).pow_dvd_iff_le_factorization (z (q x))

end WilliamsSSE.Paper.Machine
end
