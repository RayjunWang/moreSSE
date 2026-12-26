import Paper.PosLagRequest

/-! # A polynomial lag and a small signed reverse from any bounded inner inverse -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}

def right (m n t : ℕ) := m + (m+t)*m*m*n + 1
def lag (m n t : ℕ) := n + right m n t
def numeratorBits (m n t a b : ℕ) :=
  m+((n+((n+b)*n+inverseBits m t))+(m+a)*right m n t)

def reverse (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (W : Z n m) (δ : ℤ) (t : ℕ) := divideBy (ints B^n * W * ints A^right m n t) δ

structure PivotData (Y : Z m n) (W : Z n m) (δ : ℤ) (t : ℕ) : Prop where
  nonzero : δ ≠ 0
  scaled : Y*W*Y = δ • Y
  small : Pivot.Small (inverseBits m t) W
  denominator : δ.natAbs ≤ 2^((m+t)*m)

theorem choose_pivot (g : Pivot.Small t Y) : ∃ W δ, PivotData Y W δ t := by
  obtain ⟨W,δ,d,h,u,r⟩ := small_inverse g
  exact ⟨W,δ,d,h,u,r⟩

theorem PivotData.log (p : PivotData Y W δ t) :
    Nat.log 2 ((δ.natAbs^m)^n) ≤ right m n t := by
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_left p.denominator m) n
  rw [← pow_mul (2:ℕ),← pow_mul (2:ℕ)] at h
  have s := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at s
  unfold right
  omega

theorem PivotData.signed (p : PivotData Y W δ t)
    (w : Signed (ints A) (ints B) Y V l) :
    Signed (ints A) (ints B) Y (reverse A B W δ t) (lag m n t) := by
  apply scaled_reverse w p.nonzero p.scaled
  · simp
  · rw [Fintype.card_fin];unfold right;omega
  rw [Fintype.card_fin,Fintype.card_fin]
  exact p.log

theorem PivotData.size (p : PivotData Y W δ t)
    (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B)) :
    Pivot.Small (numeratorBits m n t a b) (reverse A B W δ t) := by
  have s := ((g.pow n).mul p.small).mul (f.pow (right m n t))
  intro i j
  exact (Int.natAbs_ediv_le_natAbs _ δ).trans (s i j)

end WilliamsSSE.Paper.PosLag
