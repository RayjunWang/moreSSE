import Paper.PosLagRequest
import Paper.OrbitPolynomial

/-! # A single exponent works for every column of a rectangle -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}

def Columns (A : Matrix (Fin m) (Fin m) ℕ) (Y : Z m n) :=
  ∀ j, Orbit.Screen A (Y.col j)

theorem input (f : Pivot.Small a (ints A)) (g : Pivot.Small t Y) (j : Fin n) :
    Orbit.Input A (Y.col j) a t := by
  refine ⟨fun i k => ?_,fun i => g i j⟩
  simpa using f i k

theorem accepts (f : Pivot.Small a (ints A)) (g : Pivot.Small t Y) (h : Good ((ints A)^u * Y)) :
    Columns A Y := by
  intro j
  exact (input f g j).criterion.mpr ⟨u,fun i => h i j⟩

theorem uniform (f : Pivot.Small a (ints A)) (g : Pivot.Small t Y)
    (h : Columns A Y) : Good (ints A ^ Orbit.stop m a t * Y) := by
  intro i j
  have z := (input f g j).deadline ((input f g j).criterion.mp (h j))
  rw [Fintype.card_fin] at z
  exact z i

theorem columns_iff (f : Pivot.Small a (ints A)) (g : Pivot.Small t Y) :
    Columns A Y ↔ ∃ u, Good (ints A^u * Y) :=
  ⟨fun h => ⟨_,uniform f g h⟩,fun ⟨_,h⟩ => accepts f g h⟩

theorem realize (p : Signed (ints A) (ints B) (trimmed B R) V k)
    (q : Good (ints A^u * trimmed B R)) (s : Good (ints B^v * V)) :
    At A B R (n+u) (u+v+k) := by
  refine ⟨natural (ints A^u * trimmed B R),natural (ints B^v * V),Williams.PositiveDelay.lag_iff.mp ?_,?_⟩
  · rw [ints_nat q,ints_nat s]
    exact p.delay u v
  rw [ints_nat q,intertwine p.forward,trimmed,Fintype.card_fin,Matrix.mul_assoc,← pow_add]

end WilliamsSSE.Paper.PosLag
