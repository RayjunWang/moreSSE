import Paper.SaturationBound

/-! # The truncated inverse in a rotation stays bounded uniformly in the level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

open Williams.Layer
variable {i j l : I} {c : ℝ}
  {X Y : (n : ℕ) → St (RingAt n)}
  {x y : (n : ℕ) → RingAt n}

namespace Parameter

theorem neg (g : Parameter R x) : Parameter R (fun n => -x n) := by
  obtain ⟨c,g⟩ := g
  refine ⟨c,fun n => ?_⟩
  obtain ⟨p,u,v⟩ := g n
  exact ⟨-p,by rw [map_neg,u],by rw [map_neg];exact v.neg⟩

theorem one (R : ℝ) : Parameter R (fun _ => 1) :=
  ⟨1,fun n => ⟨1,map_one _,by rw [map_one];exact fun m => (norm_one R m).le⟩⟩

theorem power (hr : 0 ≤ R) (k : ℕ) : Parameter R (fun n => tau n ^ k) :=
  ⟨R^k,fun _ => ⟨Polynomial.X^k,by rw [map_pow];rfl,
    by rw [map_pow,series_X];exact .xpow hr _⟩⟩

theorem variableX (hr : 0 ≤ R) : Parameter R tau := by
  simpa only [pow_one] using power hr 1

theorem factor (hr : 0 ≤ R) (k : ℕ) :
    Parameter R (fun n => 1-tau n * tau n ^ k) := by
  refine ⟨1+R^(k+1),fun n => ⟨1-Polynomial.X^(k+1),?_,?_⟩⟩
  · rw [map_sub,map_one,map_pow,pow_succ'];rfl
  rw [map_sub,map_one,map_pow,series_X]
  exact Size.sub hr (fun m => (norm_one R m).le) (.xpow hr _)

theorem geometric_map {B : Type} [CommRing B] (g : Z →+* B) (p : Z) (n : ℕ) :
    g (geometric p n) = geometric (g p) n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih => rw [geometric,geometric,map_add,map_one,map_mul,ih]

theorem inverse_bound (hr : 0 ≤ R) (h : R < 1) (k n : ℕ) :
    Size R (1/(1-R)) (geometric (PowerSeries.X^(k+1)) n) := by
  have hp := sub_pos.mpr h
  have b : 0 < 1/(1-R) := by positivity
  induction n with
  | zero => rw [geometric];exact .zero b.le
  | succ n ih =>
    rw [geometric]
    have t := (Size.xpow hr (k+1)).relax (show R^(k+1) ≤ R by
      simpa using pow_le_pow_of_le_one hr h.le (show 1 ≤ k+1 by omega))
    intro m
    calc
      _ ≤ 1+R*(1/(1-R)) := (norm_add hr _ _ _).trans
        (add_le_add (norm_one R m).le ((t.mul hr ih) m))
      _ = _ := by field_simp;ring

theorem inverse (hr : 0 ≤ R) (h : R < 1) (k : ℕ) :
    Parameter R (fun n => geometric (tau n * tau n ^ k) n) := by
  refine ⟨1/(1-R),fun n => ⟨geometric (Polynomial.X^(k+1)) n,?_,?_⟩⟩
  · rw [geometric_map,map_pow,pow_succ'];rfl
  rw [geometric_map,map_pow,series_X]
  exact inverse_bound hr h _ _

end Parameter

end WilliamsSSE.Paper.Saturation
end
