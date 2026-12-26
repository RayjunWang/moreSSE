import Paper.PivotGreedy
import Paper.IntegerScreen
import Paper.PosLagBits

/-! # The prescribed lag predicate as a Boolean function of the input alone -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PosLag
open Matrix Williams.Components Williams.PositiveDelay
open WilliamsSSE.Paper.Pivot (Z small_inverse inverseBits)
variable {m n a b t d k l h r u v : ℕ} {δ : ℤ}
  {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {R Y : Z m n} {W V : Z n m}
open WilliamsSSE.Paper.PerronTest (orbitTest screen)
open WilliamsSSE.Paper.Pivot (selectedInverse)

def checkSigned (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (Y : Z m n) (V : Z n m) (l : ℕ) :=
  decide (ints A*Y = Y*ints B ∧ ints B*V = V*ints A ∧ Y*V = ints A^l ∧ V*Y = ints B^l)

theorem check_signed : checkSigned A B Y V l = true ↔ Signed (ints A) (ints B) Y V l := by
  rw [checkSigned,decide_eq_true_eq]
  exact ⟨fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩,fun z => ⟨z.forward,z.reverse,z.first,z.second⟩⟩

def checkColumns (A : Matrix (Fin m) (Fin m) ℕ) (Y : Z m n) (a t : ℕ) :=
  decide (∀ j, orbitTest A (Y.col j) a t = true)

theorem check_columns (p : Pivot.Small a (ints A)) (q : Pivot.Small t Y) :
    checkColumns A Y a t = true ↔ Columns A Y := by
  rw [checkColumns,decide_eq_true_eq,Columns]
  exact forall_congr' fun j => screen (input p q j)

def lagTest (A : Matrix (Fin m) (Fin m) ℕ) (B : Matrix (Fin n) (Fin n) ℕ)
    (R : Z m n) (a b r : ℕ) :=
  let t := frontBits n b r
  let Y := trimmed B R
  let z := selectedInverse Y
  let V := reverse A B z.1 z.2 t
  checkSigned A B Y V (lag m n t) && (checkColumns A Y a t &&
    checkColumns B V b (numeratorBits m n t a b))

theorem lag_test (f : Pivot.Small a (ints A)) (g : Pivot.Small b (ints B)) (p : Pivot.Small r R) :
    lagTest A B R a b r = true ↔ Possible A B R := by
  have h := front_small g p
  have c := Pivot.chosen h
  have d : PivotData (trimmed B R) (selectedInverse (trimmed B R)).1
      (selectedInverse (trimmed B R)).2 (frontBits n b r) := ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩
  unfold lagTest
  rw [Bool.and_eq_true,Bool.and_eq_true,check_signed,check_columns f h,check_columns g (d.size f g)]
  exact (criterion f g h d).symm

end WilliamsSSE.Paper.PosLag
end
