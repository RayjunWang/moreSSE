import Paper.DelayTest
import Paper.SmallInverse

/-! # Bit bounds for the mass estimate at a successful delay -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}

open WilliamsSSE.Paper.Pivot (Small small_inverse inverseBits)
variable {t : ℕ}

theorem absolute (h : Small t R) : Small t (ints (mag R)) := by
  intro i j
  rw [ints_apply,Int.natAbs_natCast]
  exact h i j

theorem sum_bound (h : Small t (ints P)) : mass P ≤ 2^(m+(n+t)) := by
  have z : ∀ i j, P i j ≤ 2^t := fun i j => by simpa using h i j
  refine (mass_le z).trans ?_
  rw [Fintype.card_fin,Fintype.card_fin,pow_add,pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)

def limitBits (m n t k : ℕ) := n + ((m+((m+t)*k+0))+(n+t)*k)

theorem rectangular (h : Small t (ints A)) (g : Small t (ints B)) (k : ℕ) :
    Small (limitBits m n t k) (ints (LagSearch.limit A B k)) := by
  have z : Small 0 (ints (LagSearch.ones (Fin m) (Fin n))) := by intro i j; simp [LagSearch.ones]
  rw [LagSearch.limit,ints_mul,ints_mul,ints_pow,ints_pow]
  exact ((h.pow k).mul z).mul (g.pow k)

def weightBits (m n t k : ℕ) :=
  let c := (n+t)*n
  let w := inverseBits m (n+(t+c))
  n+(n+(m+((n+(c+w))+limitBits m n t k)))

theorem weight (h : Small t (ints A)) (g : Small t (ints B)) (v : Small t R)
    (w : At A B R k a P Q) (u : n ≤ a) :
    mass (B^(a+k)) ≤ 2^(weightBits m n t k) := by
  have z := g.pow n
  obtain ⟨W,δ,hδ,e,y,_⟩ := small_inverse (v.mul z)
  have x := estimate hδ (w.evaluate u (w.inverse (W:=W) e)) w.small
  have hb := (absolute (z.mul y)).mul (rectangular h g k)
  rw [← ints_mul] at hb
  exact (sum_le_sum fun i _ => sum_le_sum fun j _ => x i j).trans (sum_bound hb)

end WilliamsSSE.Paper.Words.Delay
