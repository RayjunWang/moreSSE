import Paper.FactorNil

/-! # A common forward rectangle, with the same rows in every label -/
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

abbrev Size3 (N : ℕ) := Deck (span N) Slot
abbrev Size1 (N : ℕ) := Fin (span N+1)

def system : Matrix (Size3 N) (Size3 N) ℕ := compact (span N) (returns a)
def common (N : ℕ) : Matrix (Size3 N) (Size1 N) ℕ :=
  Matrix.of fun i j => if i.1 = j then 1 else 0

theorem copy {I : Type} (U : Matrix (Size1 N) I ℕ) (i : Size3 N) (j : I) :
    (common N * U) i j = U i.1 j := by simp [common,Matrix.mul_apply]

theorem cancel_common {I : Type} {A B : Matrix (Size1 N) I ℕ}
    (h : common N * A = common N * B) : A = B := by
  ext i j
  have e := congrFun (congrFun h (i,.inl 0)) j
  simpa only [copy] using e

theorem rect (hn : 0 < N) :
    system a * common N = common N * baseGraph N := by
  ext ⟨i,r⟩ j
  rw [copy,Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ t, ∑ b, compact (span N) (returns a) (i,r) (t,b)*common N (t,b) j) =
    Renewal.graph _ _ i j
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [common,Matrix.of_apply,if_true,mul_one]
    cases j using Fin.cases with
    | zero => simp only [compact_home,row_sum a hn,Renewal.back]
    | succ t =>
      have h : t.val = i.val ↔ i=t.castSucc := ⟨fun e => Fin.ext e.symm,fun e => e ▸ rfl⟩
      by_cases e : i=t.castSucc <;> simp [Renewal.graph,h,e,compact_next]
  intro t _ ne
  simp [common,ne]

theorem pass {A : Matrix I I K} {D : Matrix I J K} {B : Matrix J J K}
    (e : A * D = D * B) (n : ℕ) : A^n * D = D * B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← pow_succ]

def lag (N : ℕ) := 2*(span N+1)

theorem projected (hn : 0 < N) :
    repeatBlock (span N) drop * ints (system a ^ lag N) = 0 := by
  have h := commute (span N) (dropped_blocks a hn)
  rw [ints_pow,system,ints_compact,← pass h.symm,lag,vanished a hn,Matrix.zero_mul]

end WilliamsSSE.Paper.Factorial
end
