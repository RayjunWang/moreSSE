import Paper.ThirdCharges

/-! # Evaluation of the level-three coordinate within the operation bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods.Arithmetic
open Williams.PositiveDelay Williams.StationaryTriangles WilliamsSSE.Signed
open Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n : ℕ}

theorem prepared (m n : ℕ) :
    Term (inputs m n) (charges m n) (fun x => threeSum x.1 x.2) := by
  have h := constants m n
  have a := sum h (fun i => sum h (fun j => sum h (fun u => sum h (first_cost i j u))))
  have b := sum h (fun i => sum h (rest_cost i))
  exact (table_cost m n).chain (a.add b)

theorem total (m n : ℕ) :
    Term (inputs m n) (51*m^3*n) (fun x => threeSum x.1 x.2) := by
  rcases m.eq_zero_or_pos with rfl|a
  · simp only [threeSum,univ_eq_empty,sum_empty,add_zero]
    exact Cost.bound ((basic _ _).get 0) (Nat.zero_le _)
  rcases n.eq_zero_or_pos with rfl|b
  · simp only [threeSum,univ_eq_empty,sum_empty,sum_const_zero,add_zero]
    exact Cost.bound ((basic _ _).get 0) (Nat.zero_le _)
  exact (prepared m n).bound (charges_le a b)

theorem coordinate (m n N : ℕ) (h : 3 ≤ N) :
    ∃ f : Pair m n → ℤ, Term (inputs m n) (51*m^3*n) f ∧
      ∀ x, atLevel 2 (SG.project h ((SG.rule N).cost x.1 x.2)) = (f x : Fin 3) :=
  ⟨_,total m n,fun x => signed_three h x.1 x.2⟩

end WilliamsSSE.Paper.LowPeriods.Arithmetic
end
