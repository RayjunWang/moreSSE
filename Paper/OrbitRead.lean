import Paper.OrbitInspect

/-! # Two scalar inputs agreeing through time 2d give identical tests -/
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

theorem scan_le (x : Seq) (d : ℕ) : scan x d ≤ d := by
  classical
  apply Finset.sup_le
  intro i hi
  simpa using mem_range.mp (mem_filter.mp hi).1

variable {g : ℕ → ℝ}

theorem read_value (p : ∀ i ≤ 2*d, f i = g i) (w : k ≤ d) (c : Col k) :
    value f c = value g c := by
  have e (i : ℕ) (t : i ≤ 2*d) : complexify f i = complexify g i := by
    rw [complexify,complexify,p _ t]
  have b : combo (complexify f) c 0 = combo (complexify g) c 0 := by
    rw [combo,combo]
    exact sum_congr rfl (fun i _ => by rw [e _ (by omega)])
  rw [value,value,corrected,corrected,b,e _ (by omega)]

theorem inspect_eq (p : ∀ i ≤ 2*d, f i = g i) : inspect f d ↔ inspect g d := by
  have t : Agrees (diff f) (diff g) (2*d) := by
    intro i hi
    rw [diff,diff,p (i+1) (by omega),p i (by omega)]
  have w := scan_le (diff g) d
  unfold inspect Pass
  rw [t.scan_eq,t.fit_eq w,t.companion_eq w,read_value p w]

end WilliamsSSE.Paper.Orbit
end
