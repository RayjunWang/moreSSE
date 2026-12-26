import Paper.TraceQuotientRing

/-!
# A dimension bound for vanishing of ideal powers
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.RegularTrace
open Module WilliamsSSE.Order
variable {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]

variable {J : Ideal D}

omit [FiniteDimensional ℚ D] [Algebra ℚ D] in
theorem descent (hJ : IsNilpotent J) (n : ℕ) (h : J^n ≠ ⊥) :
    J^(n+1) < J^n := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ _)) ?_
  intro g
  have e (m : ℕ) : J^(n+m) = J^n := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc,Submodule.pow_succ,ih,← Submodule.pow_succ,g]
  obtain ⟨m,z⟩ := hJ
  apply h
  exact le_bot_iff.mp ((e m).symm.le.trans ((Ideal.pow_le_pow_right (Nat.le_add_left m n)).trans_eq z))

def space (J : Ideal D) (n : ℕ) : Submodule ℚ D :=
  (J^n).restrictScalars ℚ

theorem height (hJ : IsNilpotent J) (n : ℕ) :
    finrank ℚ (space J n) ≤ finrank ℚ D - n := by
  induction n with
  | zero => exact Submodule.finrank_le _
  | succ n ih =>
    by_cases e : J^n = ⊥
    · have f : J^(n+1) = ⊥ := le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans_eq e)
      have t : space J (n+1) = ⊥ := by rw [space,f]; rfl
      rw [Submodule.finrank_eq_zero.mpr t]
      exact Nat.zero_le _
    have g : space J (n+1) < space J n := descent hJ n e
    have step := Submodule.finrank_lt_finrank_of_lt g
    omega

theorem vanishes (hJ : IsNilpotent J) : J ^ finrank ℚ D = ⊥ := by
  have z := height hJ (finrank ℚ D)
  rw [Nat.sub_self] at z
  have e : space J (finrank ℚ D) = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero z)
  apply bot_unique
  intro x hx
  have a : x ∈ space J (finrank ℚ D) := hx
  rw [e,Submodule.mem_bot] at a
  exact Ideal.mem_bot.mpr a

theorem power (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] :
    (Ring.jacobson D) ^ finrank ℚ D = ⊥ := by
  let _ : IsArtinianRing D := IsArtinianRing.of_finite ℚ D
  apply vanishes
  rw [← Ideal.jacobson_bot]
  exact IsArtinianRing.isNilpotent_jacobson_bot

end WilliamsSSE.Paper.RegularTrace
end
