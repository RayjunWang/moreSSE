import Paper.FactorEntries

/-! # The invariant column and the induced quotient blocks -/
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

theorem row (i : Slot) : ∑ j, diagram a i j = basePoly N := by
  simp only [diagram,Matrix.sub_apply,Finset.sum_sub_distrib,fixes,flat,Matrix.of_apply,
    Finset.sum_const,Finset.card_univ,identity]
  simp [Slot,nsmul_eq_mul]

theorem row_sum (hn : 0 < N) (n : Fin (span N + 1)) (i : Slot) :
    ∑ j, returns a n.val i j = weight N (n.val+1) := by
  apply Nat.cast_injective (R:=ℤ)
  rw [Nat.cast_sum]
  have t := congrArg (fun z : Z => -z.coeff (n.val+1)) (row a i)
  simpa [finsetSum_coeff,basePoly,coeff_sub,coeff_one,Renewal.series_coeff,n.isLt,
    returns_coeff a hn] using t

theorem many (hn : 0 < N) (l : N ≤ n) (h : n ≤ span N) (i j : Slot) :
    0 < returns a n i j := by
  have p := inside a hn i j l h
  rw [← returns_coeff a hn] at p
  exact_mod_cast p

theorem blank (hn : 0 < N) (e : n < N ∨ span N < n) : returns a n = 0 := by
  ext i j
  have p := outside a hn i j e
  rw [← returns_coeff a hn] at p
  exact_mod_cast p

def drop : Matrix (Fin 2) Slot ℤ := Matrix.of fun i j =>
  if j = .inl i then 1 else if j = .inr () then -1 else 0

theorem dropped {I : Type} (A : Matrix Slot I ℤ) (i : Fin 2) (j : I) :
    (drop*A) i j = A (.inl i) j - A (.inr ()) j := by
  simp [Matrix.mul_apply,Fintype.sum_sum_type,drop,sub_eq_add_neg]

def signed (n : ℕ) := -Elementary.layer (pair a) (n+1)

theorem dropped_blocks (hn : 0 < N) (n : ℕ) :
    drop * ints (returns a n) = signed a n * drop := by
  ext i j
  rw [dropped,ints_apply,ints_apply,returns_coeff a hn,returns_coeff a hn]
  cases j with
  | inl j =>
    simp [diagram,flat,triple,left,coeff_sub,Matrix.mul_apply,drop,signed,Elementary.layer]
  | inr j =>
    simp [diagram,flat,triple,left,arm,coeff_sub,coeff_one,coeff_add,
      Matrix.mul_apply,drop,signed,Elementary.layer,Fin.sum_univ_two]

end WilliamsSSE.Paper.Factorial
end
