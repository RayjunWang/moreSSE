import Paper.ListsCompress

/-! # Coding a lift by its integer coefficients modulo b -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ReductionLists
open Williams Williams.Marks Finset
variable {I M N : Type*} [Fintype I] [DecidableEq I] [AddCommGroup M] [AddCommGroup N]
  {S : Finset I} {v w : I → M} {a b : ℕ}


def residue (hb : 0 < b) (n : ℤ) : Fin b := by
  have lt := Int.emod_lt_of_pos n (show (0:ℤ) < b by omega)
  exact ⟨(n % (b:ℤ)).toNat,by omega⟩

theorem residue_smul (hb : 0 < b) (n : ℤ) (x : N) (kill : b • x = 0) :
    (residue hb n).val • x = n • x := by
  have pos : (0:ℤ) < b := by omega
  have ne := Int.emod_nonneg n pos.ne'
  change (n % (b:ℤ)).toNat • x = _
  rw [← natCast_zsmul x, Int.toNat_of_nonneg ne,Int.emod_def,sub_smul,
    mul_comm (b:ℤ),mul_smul,natCast_zsmul,kill,smul_zero,sub_zero]

omit [DecidableEq I] in
theorem injective_bound [Module.IsTorsionFree ℤ M] (h : Module.rank ℤ M ≤ a)
    (hb : 0 < b) (π : M →+ N) (sur : Function.Surjective π)
    (kill : ∀ y : N, b • y = 0) (f : I → N) (inj : Function.Injective f) :
    Fintype.card I ≤ b^a := by
  classical
  choose v hv using fun i => sur (f i)
  obtain ⟨T,w,n,u⟩ := shorten h v
  choose c hc using u
  let d (i : I) (j : T) := residue hb (c i j)
  have recov (i : I) : ∑ j : T, (d i j).val • π (w j) = f i := by
    simp_rw [d,residue_smul hb _ _ (kill _),← map_zsmul]
    rw [← map_sum,hc,hv]
  have di : Function.Injective d := by
    intro i j e
    apply inj
    rw [← recov i,← recov j,e]
  have p := Fintype.card_le_of_injective d di
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at p
  exact p.trans (Nat.pow_le_pow_right hb n)

end WilliamsSSE.Paper.ReductionLists
end
