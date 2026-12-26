import Paper.RootDeletion

/-!
# Splitting off a normalized right eigenvector
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

theorem complement (h : x ≠ 0) (z : ℂ) : ∃ y, x ⬝ᵥ y = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change x i ≠ 0 at hi
  refine ⟨Pi.single i (z / x i),?_⟩
  simp [dotProduct,Pi.single_apply]
  rw [mul_comm,div_mul_cancel₀ _ hi]

omit [DecidableEq I] in
theorem remove (h : M *ᵥ x = z • x) (p : x ⬝ᵥ y = z) :
    (M - vecMulVec x y) * vecMulVec x y = 0 := by
  rw [sub_mul,mul_vecMulVec,h,smul_vecMulVec,vecMulVec_mul_vecMulVec,
    dotProduct_comm y,p,vecMulVec_smul,sub_self]

theorem component (h : z ∈ M.charpoly.roots) :
    ∃ T P : Matrix I I ℂ, T + P = M ∧ T * P = 0 ∧ P * P = z • P ∧ P.trace = z ∧
      ({0} : Multiset ℂ) + M.charpoly.roots = T.charpoly.roots + {z} := by
  obtain ⟨x,hx,he⟩ := (Orbit.root_iff (a:=z) (V:=M)).mp
    (by simpa only [Orbit.eigenlist,Multiset.mem_toList] using h)
  obtain ⟨y,p⟩ := complement hx z
  have e := remove he p
  obtain ⟨i,_⟩ := Function.ne_iff.mp hx
  have d := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  refine ⟨_,_,sub_add_cancel M (vecMulVec x y),e,?_,?_,?_⟩
  · rw [vecMulVec_mul_vecMulVec,dotProduct_comm y,p,vecMulVec_smul]
  · rw [trace_vecMulVec,p]
  simpa only [sub_add_cancel] using roots_delete d p e

theorem left_power (h : T * P = 0) (k : ℕ) : T * (T+P)^k = T^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,ih,mul_add,pow_succ T k,Matrix.mul_assoc _ T P,h,
      mul_zero,add_zero,pow_succ T (k+1),pow_succ T k]

theorem right_power (h : T * P = 0) (q : P * P = z • P) (k : ℕ) :
    (T+P)^k * P = z^k • P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,Matrix.mul_smul,add_mul,h,zero_add,q,
      smul_smul,pow_succ]

theorem trace_delete (h : T * P = 0) (q : P * P = z • P) (t : P.trace = z)
    {k : ℕ} (hk : 0 < k) : trace ((T+P)^k) = trace (T^k) + z^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,mul_add,trace_add,trace_mul_comm _ T,left_power h,
    right_power h q,trace_smul,t,smul_eq_mul,pow_succ z]

end WilliamsSSE.Paper.PeriodEstimate
end
