import Paper.FactorCompact

/-! # Recovering a matrix polynomial by reading the base of its compact companion -/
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

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [Semiring K]

open Elementary
variable {P : Matrix I I Z} {G : ℕ → Matrix I I ℤ} {g : Deck m I → M}

omit [Fintype I] in
theorem assemble (h : Delay.Fits (m+1) P) (e : ∀ n, G n = -layer P (n+1)) :
    P = 1 - ∑ i : Fin (m+1), high (i.val+1) (G i.val) := by
  apply layer_ext
  intro n
  rw [layer_sub,layer_one,Delay.layer_sum]
  simp only [high_coeff]
  cases n with
  | zero => simp [h.1]
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ.injEq,zero_sub]
    by_cases l : n < m+1
    · rw [Finset.sum_eq_single_of_mem (⟨n,l⟩ : Fin (m+1)) (Finset.mem_univ _)]
      · simp [e]
      intro i _ ne
      exact if_neg (fun t => ne (Fin.ext t.symm))
    rw [h.2 _ (by omega),eq_comm,neg_eq_zero]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

def baseRow (g : Deck m I → M) (i : I) := g (0,i)

theorem advance (g : Deck m I → M) (G : ℕ → Matrix I I ℤ) (i : Fin m) (j : I) :
    Marks.cols g (cm (compact m G)) (i.succ,j) = g (i.castSucc,j) := by
  simp [Marks.cols,Marks.ev,Fintype.sum_prod_type,compact_next,cm,
    ite_and,ite_smul]

theorem forced (u : Marks.cols g (turn (compact m G)) = 0) (i : Fin (m+1)) (j : I) :
    (X:Z)^i.val • baseRow g j = g (i,j) := by
  induction i using Fin.induction with
  | zero => simp [baseRow]
  | succ i ih =>
    have v := congrFun (turn_iff.mp u) (i.succ,j)
    rw [Pi.smul_apply,advance] at v
    rw [Fin.val_succ,pow_succ',mul_smul,← Fin.val_castSucc i,ih,v]

theorem base_cols (u : Marks.cols g (turn (compact m G)) = 0) (j : I) :
    (X:Z) • Marks.cols g (cm (compact m G)) (0,j) =
      Marks.cols (baseRow g) (∑ i : Fin (m+1), high (i.val+1) (G i.val)) j := by
  rw [Delay.cols_sum,Finset.sum_apply]
  simp only [Marks.cols,Marks.ev,Matrix.col,Matrix.transpose_apply,
    Fintype.sum_prod_type,Finset.smul_sum,cm,Matrix.map_apply,compact_home,
    high,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  rw [← forced u,pow_succ',mul_smul,mul_smul,smul_comm (C _)]

theorem recover (h : Delay.Fits (m+1) P) (e : ∀ n, G n = -layer P (n+1))
    (u : Marks.cols g (turn (compact m G)) = 0) : Marks.cols (baseRow g) P = 0 := by
  rw [assemble h e,Delay.cols_sub,cols_id,sub_eq_zero]
  funext j
  rw [← base_cols u]
  exact (congrFun (turn_iff.mp u) (0,j)).symm

end WilliamsSSE.Paper.Factorial
end
