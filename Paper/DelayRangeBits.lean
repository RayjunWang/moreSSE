import Paper.DelayRange

/-! # The bit length of the search limit itself -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}

open WilliamsSSE.Paper.Pivot (Small small_inverse inverseBits)
variable {t : ℕ}


theorem mass_limit (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R) :
    let W := (Pivot.selectedInverse (stationary R B)).1
    massLimit A B W k ≤ 2^weightBits m n t k := by
  have z := g.pow n
  have q := Pivot.sharp_selected (v.mul z)
  have b : Small (inverseBits m (n+(t+(n+t)*n)))
      (Pivot.selectedInverse (stationary R B)).1 :=
    q.weaken (by unfold inverseBits; omega)
  have f := (absolute (z.mul b)).mul (rectangular h g k)
  rw [← ints_mul] at f
  exact sum_bound f

theorem byMinor_bits (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R) :
    byMinor A B R k ≤ 2^bits m n t k :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (mass_limit h g v) 1)) n).trans (budget m n t k)

end WilliamsSSE.Paper.Words.Delay
end
