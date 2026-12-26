import Paper.FactorIndex

/-! # An integral positive left eigenvector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.PositiveDelay
variable {i d h : ℕ}

open Finset Matrix

def ray (N : ℕ) (i : Fin (span N + 1)) := rate N ^ (span N-i.val)

theorem ray_pos (hn : 0 < N) (i : Fin (span N+1)) : 0 < ray N i :=
  pow_pos (rate_pos hn) _

theorem ray_term (r : Fin (span N + 1)) :
    ray N r * weight N (r.val+1) =
      if N ≤ r.val then 3*piece N * rate N ^ span N else 0 := by
  simp only [ray,weight,chunk,Nat.lt_succ_iff,Nat.add_sub_cancel]
  split
  · rw [← mul_assoc 3,mul_left_comm,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ r.isLt)]
  simp

theorem boundary (hn : 0 < N) :
    ∑ r, ray N r * weight N (r.val+1) = rate N * ray N 0 := by
  let i : Fin (span N+1) := ⟨N,by rw [order hn];omega⟩
  have c : (univ.filter (fun r : Fin (span N+1) => N ≤ r.val)) = Ici i := by
    ext r
    simp only [mem_filter,mem_univ,true_and,mem_Ici]
    rfl
  simp only [ray_term]
  rw [← Finset.sum_filter,c,Finset.sum_const,smul_eq_mul,Fin.card_Ici]
  have e : span N+1-i.val = width N := by change span N+1-N = _; rw [order hn]; rfl
  rw [e,← mul_assoc,ray,Fin.val_zero,Nat.sub_zero]
  rfl

theorem eigen (hn : 0 < N) : ray N ᵥ* baseGraph N = rate N • ray N := by
  funext i
  rw [Matrix.vecMul,dotProduct,Pi.smul_apply,smul_eq_mul]
  cases i using Fin.cases with
  | zero =>
    simpa only [baseGraph,Renewal.back] using boundary hn
  | succ i =>
    rw [sum_eq_single_of_mem i.castSucc (mem_univ _)]
    · rw [baseGraph,Renewal.rise (i:=i.castSucc) (j:=i.succ) rfl,mul_one,ray,ray,
        Fin.val_castSucc,Fin.val_succ,show span N-i.val = span N-(i.val+1)+1 by omega,pow_succ']
    intro j _ ne
    have e : i.val ≠ j.val := fun t => ne (Fin.ext t.symm)
    simp [baseGraph,Renewal.graph,e]

theorem perron (hn : 0 < N) : 0 < rate N ∧
    ∃ v : Fin (span N+1) → ℕ, (∀ i, 0 < v i) ∧ v ᵥ* baseGraph N = rate N • v :=
  ⟨rate_pos hn,ray N,ray_pos hn,eigen hn⟩

end WilliamsSSE.Paper.Factorial
end
