import Paper.ChartProduct
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Rectangular coefficient products as ordinary formal power series
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts.FiniteChart
open Williams.Subdivision Matrix Finset
variable {I J K : Type} {u v a b i j n : ℕ}

def series (f : ℕ → Matrix I J ℕ) : Matrix I J (PowerSeries ℤ) :=
  fun i j => PowerSeries.mk (fun n => (f n i j : ℤ))

def delayed (f : ℕ → Matrix I J ℕ) : Matrix I J (PowerSeries ℤ) :=
  (PowerSeries.X : PowerSeries ℤ) • series f

theorem series_coeff (f : ℕ → Matrix I J ℕ) (i : I) (j : J) (n : ℕ) :
    PowerSeries.coeff n (series f i j) = (f n i j : ℤ) :=
  PowerSeries.coeff_mk n _

theorem delayed_coeff (f : ℕ → Matrix I J ℕ) (i : I) (j : J) (n : ℕ) :
    PowerSeries.coeff (n+1) (delayed f i j) = (f n i j : ℤ) := by
  rw [delayed,Matrix.smul_apply,smul_eq_mul,PowerSeries.coeff_succ_X_mul,series_coeff]

theorem delayed_zero (f : ℕ → Matrix I J ℕ) (i : I) (j : J) :
    PowerSeries.coeff 0 (delayed f i j) = 0 := by
  rw [delayed,Matrix.smul_apply,smul_eq_mul,PowerSeries.coeff_zero_X_mul]

theorem polynomial {f : ℕ → Matrix I J ℕ} (h : FiniteList f) (i : I) (j : J) :
    ∃ p : Polynomial ℤ, (p : PowerSeries ℤ) = delayed f i j := by
  obtain ⟨l,a⟩ := h
  refine ⟨PowerSeries.trunc (l+1) (delayed f i j),PowerSeries.ext (fun n => ?_)⟩
  rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
  split
  · rfl
  next hm =>
    cases n with
    | zero => omega
    | succ n => rw [delayed_coeff,a n (by omega),Matrix.zero_apply,Nat.cast_zero]

theorem series_shift (f : ℕ → Matrix I J ℕ) : series (shift f) = delayed f := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [series_coeff]
  cases n with
  | zero => rw [shift,Matrix.zero_apply,Nat.cast_zero,delayed_zero]
  | succ n => rw [shift,delayed_coeff]

theorem series_add (f g : ℕ → Matrix I J ℕ) : series (f+g) = series f + series g := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [series_coeff,Pi.add_apply,Matrix.add_apply,Nat.cast_add,Matrix.add_apply,
    map_add,series_coeff,series_coeff]

theorem series_conv [Fintype J] (f : ℕ → Matrix I J ℕ) (g : ℕ → Matrix J K ℕ) :
    series (conv f g) = series f * series g := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  rw [series_coeff,conv,Matrix.sum_apply,Nat.cast_sum,Matrix.mul_apply,map_sum]
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    series_coeff,Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm]

end WilliamsSSE.Paper.Cuts.FiniteChart
end
