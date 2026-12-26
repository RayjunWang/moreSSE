import Paper.RootSimple
import Mathlib.Analysis.Real.Sqrt

/-!
# A uniform radius below the Perron root
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PeriodEstimate
open Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]
  {M T P : Matrix I I ℂ} {z : ℂ} {x y : I → ℂ} {k n : ℕ}

open Filter Topology
variable {r : ℝ}

open Stationary Perron Signed Periods Streams Growth
variable {m d : ℕ} {A : Mat m m} {v w : Fin m → ℝ}

structure Radius (A : Mat m m) (r s : ℝ) : Prop where
  above : Real.sqrt r < s
  below : s < r
  others : ∀ z ∈ (complexA A).charpoly.roots, z ≠ (r : ℂ) → ‖z‖ < s

theorem finite_gap {t : ℝ} (a : t < r) (l : Multiset ℂ)
    (h : ∀ z ∈ l, z ≠ (r : ℂ) → ‖z‖ < r) :
    ∃ s, t < s ∧ s < r ∧ ∀ z ∈ l, z ≠ (r : ℂ) → ‖z‖ < s := by
  induction l using Multiset.induction_on with
  | empty =>
    obtain ⟨s,hs,lt⟩ := exists_between a
    exact ⟨s,hs,lt,by simp⟩
  | cons w l ih =>
    obtain ⟨s,hs,lt,p⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    by_cases e : w = (r : ℂ)
    · refine ⟨s,hs,lt,?_⟩
      rintro z hz ne
      exact p z ((Multiset.mem_cons.mp hz).resolve_left (fun g => ne (g.trans e))) ne
    obtain ⟨u,g,hu⟩ := exists_between (max_lt lt (h w (Multiset.mem_cons_self _ _) e))
    obtain ⟨l₁,l₂⟩ := max_lt_iff.mp g
    refine ⟨u,hs.trans l₁,hu,?_⟩
    intro z hz ne
    rcases Multiset.mem_cons.mp hz with rfl|q
    · exact l₂
    exact (p z q ne).trans l₁

theorem has_radius (h : PerronPair A r v w) (hr : 1 < r) : ∃ s, Radius A r s := by
  obtain ⟨s,a,b,c⟩ := finite_gap (Real.sqrt_lt_self_iff.mpr hr)
    (complexA A).charpoly.roots (fun _ hz => strict h hz)
  exact ⟨s,a,b,c⟩

theorem trace_cap (h : PerronPair A r v w) (hk : 0 < k) :
    (↑(trace (A^k)) : ℝ) ≤ m * r^k := by
  have b := trace_bound (bounded h) hk
  simpa only [trace_cast,Fintype.card_fin,Complex.norm_natCast] using b

theorem trace_estimate (h : PerronPair A r v w) (hk : 0 < k) {s : ℝ} (e : Radius A r s) :
    |(↑(trace (A^k)) : ℝ) - r^k| ≤ m * s^k := by
  have b := (projection h).trace_error hk ((Real.sqrt_nonneg _).trans e.above.le)
    (fun z hz u => (e.others z hz u).le)
  have c : ((↑(trace (A^k)) : ℝ) : ℂ) - (r : ℂ)^k =
      (((↑(trace (A^k)) : ℝ) - r^k : ℝ) : ℂ) := by simp
  rw [trace_cast,← Complex.ofReal_natCast,c,Complex.norm_real,Real.norm_eq_abs,
    Fintype.card_fin] at b
  exact b

end WilliamsSSE.Paper.PeriodEstimate
end
