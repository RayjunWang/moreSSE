import Paper.FactorIncidence

/-! # Shift equivalences of exactly the displayed lag -/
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
open Williams.Components

theorem third (hn : 0 < N) (i : Size1 N) (j : Size3 N) (r : Slot) :
    (system a ^ lag N) (i,r) j = (system a ^ lag N) (i,.inr ()) j := by
  cases r with
  | inr j => rfl
  | inl r =>
    let A := ints (system a ^ lag N)
    have e : (repeatBlock (span N) drop * A) (i,r) j = 0 :=
      congrFun (congrFun (projected a hn) (i,r)) j
    let B : Matrix Slot (Size3 N) ℤ := Matrix.of fun b c => A (i,b) c
    have t : (drop*B) r j = 0 := by
      simpa only [B,Matrix.mul_apply,Fintype.sum_prod_type,repeatBlock,Matrix.of_apply,
        ite_mul,zero_mul,← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using e
    rw [dropped,sub_eq_zero] at t
    exact Nat.cast_injective (R:=ℤ) t

def backward : Matrix (Size1 N) (Size3 N) ℕ :=
  Matrix.of fun i j => (system a ^ lag N) (i,.inl 0) j

theorem descends (hn : 0 < N) :
    common N * backward a = system a ^ lag N := by
  ext ⟨i,r⟩ j
  rw [copy]
  exact (third a hn i j (.inl 0)).trans (third a hn i j r).symm

theorem shift (hn : 0 < N) :
    Lag (system a) (baseGraph N) (common N) (backward a) (lag N) := by
  have u := rect a hn
  have t := descends a hn
  refine ⟨u,?_,t,?_⟩
  · apply cancel_common
    rw [← Matrix.mul_assoc,← u,Matrix.mul_assoc,t,← Matrix.mul_assoc,t,← pow_succ',pow_succ]
  apply cancel_common
  rw [← Matrix.mul_assoc,t,pass u]

end WilliamsSSE.Paper.Factorial
end
