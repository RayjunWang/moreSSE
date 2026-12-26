import Paper.DelayPolynomial
import Paper.MinorSharp

/-! # The delay range for an arbitrary scaled inner inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Words.Delay
open Finset Matrix Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat)
variable {m n r k a b d j l : ℕ} {A : Mat m m} {B : Mat n n}
  {P : Mat m n} {Q : Mat n m} {R : Matrix (Fin m) (Fin n) ℤ}

open WilliamsSSE.Paper.Pivot (Small small_inverse inverseBits)
variable {t : ℕ}


def massLimit (A : Mat m m) (B : Mat n n) (W : Z n m) (k : ℕ) :=
  mass (mag (ints B ^ n * W) * LagSearch.limit A B k)

def searchLimit (A : Mat m m) (B : Mat n n) (W : Z n m) (k : ℕ) :=
  n + period n * (1 + massLimit A B W k)

theorem least_below {W : Z n m} {δ : ℤ} (q : δ ≠ 0)
    (e : stationary R B * W * stationary R B = δ • stationary R B)
    (p : Possible A B R k) : Nat.find p < searchLimit A B W k := by
  obtain ⟨P,Q,w⟩ := Nat.find_spec p
  by_cases g : n ≤ Nat.find p
  · have v := estimate q (w.evaluate g (w.inverse (W:=W) e)) w.small
    exact (minimal_early p).bound (period_pos n) period_big
      (sum_le_sum fun i _ => sum_le_sum fun j _ => v i j)
  unfold searchLimit
  omega

theorem range_iff {W : Z n m} {δ : ℤ} (q : δ ≠ 0)
    (e : stationary R B * W * stationary R B = δ • stationary R B) :
    Possible A B R k ↔ ∃ a : Fin (searchLimit A B W k), Fits A B R k a := by
  exact ⟨fun p => ⟨⟨_,least_below q e p⟩,Nat.find_spec p⟩, fun ⟨_,h⟩ => ⟨_,h⟩⟩

def byMinor (A : Mat m m) (B : Mat n n) (R : Z m n) (k : ℕ) :=
  searchLimit A B (Pivot.selectedInverse (stationary R B)).1 k

theorem byMinor_iff :
    Possible A B R k ↔ ∃ a : Fin (byMinor A B R k), Fits A B R k a := by
  have e := Pivot.selected (stationary R B)
  exact range_iff e.1 (Pivot.local_inverse e.1 e.2)

end WilliamsSSE.Paper.Words.Delay
end
