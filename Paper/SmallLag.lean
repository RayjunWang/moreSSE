import Paper.SmallReturn

/-! # A common incidence and a reverse matrix at lag twice the number of levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}

theorem third (q : repeatBlock m drop * ints (front m S ^ (2*(m+1))) = 0) (i : Fin (m+1)) (j : Deck m Slot) (r : Slot) :
    (front m S ^ (2*(m+1))) (i,r) j = (front m S ^ (2*(m+1))) (i,.inr ()) j := by
  cases r with
  | inr j => rfl
  | inl r =>
    let A := ints (front m S ^ (2*(m+1)))
    have e : (repeatBlock m drop * A) (i,r) j = 0 :=
      congrFun (congrFun (q) (i,r)) j
    let B : Matrix Slot (Deck m Slot) ℤ := Matrix.of fun b c => A (i,b) c
    have t : (drop*B) r j = 0 := by
      simpa only [B,Matrix.mul_apply,Fintype.sum_prod_type,repeatBlock,Matrix.of_apply,
        ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using e
    rw [dropped,sub_eq_zero] at t
    exact Nat.cast_injective (R:=ℤ) t

def backward (m : ℕ) (S : ℕ → Matrix Slot Slot ℕ) : Matrix (Fin (m+1)) (Deck m Slot) ℕ :=
  Matrix.of fun i j => (front m S ^ (2*(m+1))) (i,.inl 0) j

theorem descends (q : repeatBlock m drop * ints (front m S ^ (2*(m+1))) = 0) :
    incidence m * backward m S = front m S ^ (2*(m+1)) := by
  ext ⟨i,r⟩ j
  rw [duplicate]
  exact (third q i j (.inl 0)).trans (third q i j r).symm

theorem shift (l : ∀ n : Fin (m+1), ∀ i, ∑ j, S n.val i j = p (n.val+1))
    (q : repeatBlock m drop * ints (front m S ^ (2*(m+1))) = 0) :
    Lag (front m S) (scalar m p) (incidence m) (backward m S) ((2*(m+1))) := by
  have u := square l
  have t := descends q
  refine ⟨u,?_,t,?_⟩
  · apply cancellation
    rw [← Matrix.mul_assoc,← u,Matrix.mul_assoc,t,← Matrix.mul_assoc,t,← pow_succ',pow_succ]
  apply cancellation
  rw [← Matrix.mul_assoc,t,pass u]


end WilliamsSSE.Paper.SmallGraphs
end

