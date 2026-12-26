import Paper.OrbitTest
import Mathlib.Tactic.LinearCombination

/-! # A conserved quantity for the finite limit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
variable {f : ℕ → ℝ}

def complexify (f : ℕ → ℝ) : Seq := fun i => ↑(f i)
def total (c : Col k) := ∑ i, c i
def corrected (f : ℕ → ℝ) (c : Col k) (n : ℕ) :=
  complexify f (n+k) - combo (complexify f) c n

def value (f : ℕ → ℝ) (c : Col k) := corrected f c 0 / (1-total c)

theorem denominator (p : Test (companion x k)) (s : Least x c) : 1-total c ≠ 0 := by
  intro e
  have z := sub_eq_zero.mp e
  have b : Recurs (geometric 1) c := by
    intro i
    simpa only [combo,geometric,one_pow,one_mul,total] using z
  exact p.reject s b (by simp)

theorem difference (f : ℕ → ℝ) (i : ℕ) :
    diff f i = complexify f (i+1) - complexify f i := by
  simp [complexify,diff]

theorem derivative (f : ℕ → ℝ) (c : Col k) (n : ℕ) :
    combo (diff f) c n = combo (complexify f) c (n+1) - combo (complexify f) c n := by
  simp only [combo,difference,sub_mul,sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [show n+j.val+1 = n+1+j.val by omega])

theorem conserved (s : Recurs (diff f) c) (n : ℕ) :
    corrected f c n = corrected f c 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have w := s n
    rw [difference,derivative] at w
    rw [← ih,corrected,corrected,show n+1+k = n+k+1 by omega]
    linear_combination w

theorem total_limit (p : Tendsto x atTop (𝓝 a)) (c : Col k) :
    Tendsto (combo x c) atTop (𝓝 (a*total c)) := by
  have h (i : Fin k) (_ : i ∈ univ) :
      Tendsto (fun m => x (m+i.val)*c i) atTop (𝓝 (a*c i)) :=
    (p.comp (tendsto_add_atTop_nat i.val)).mul_const (c i)
  rw [total,mul_sum]
  exact tendsto_finsetSum univ h

theorem corrected_limit (p : Tendsto (complexify f) atTop (𝓝 a))
    (s : Recurs (diff f) c) (z : 1-total c ≠ 0) : a = value f c := by
  have h : Tendsto (corrected f c) atTop (𝓝 (a-a*total c)) :=
    (p.comp (tendsto_add_atTop_nat k)).sub (total_limit p c)
  have w : corrected f c = fun _ => corrected f c 0 := funext (conserved s)
  rw [w] at h
  rw [value,eq_div_iff z,mul_sub,mul_one]
  exact tendsto_nhds_unique h tendsto_const_nhds

end WilliamsSSE.Paper.Orbit
end
