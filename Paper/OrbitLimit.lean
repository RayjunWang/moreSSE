import Paper.OrbitConstant

/-! # Finite sign test and the quantitative crossing in the stable branch -/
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

theorem tends (p : Summable (diff f)) :
    Tendsto (complexify f) atTop (𝓝 ((∑' i, diff f i)+complexify f 0)) := by
  have t := p.hasSum.tendsto_sum_nat.add_const (complexify f 0)
  have e (n : ℕ) : (∑ i ∈ range n, diff f i)+complexify f 0 = complexify f n := by
    simp only [difference,sum_range_sub,sub_add_cancel]
  have w : (fun n => (∑ i ∈ range n, diff f i)+complexify f 0) = complexify f := funext e
  rwa [w] at t

theorem finite_limit (p : Summable (diff f)) (q : Test (companion (diff f) k))
    (s : Least (diff f) c) : Tendsto f atTop (𝓝 (value f c).re) := by
  have h := tends p
  rw [corrected_limit h s.recurrence (denominator q s)] at h
  have b := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,complexify,Complex.ofReal_re] using b

theorem dominated (p : Rising f N) (t : Tendsto f atTop (𝓝 A)) (e : N ≤ i) :
    f i ≤ A := by
  apply ge_of_tendsto t
  exact (eventually_ge_atTop i).mono (fun _ j => p.mono e j)

theorem stable_crossing (h : 2 ≤ K) (p : Small K l) (q : 0 ≤ A)
    (g : Seed (diff f) l.length A) (e : Kills l (diff f))
    (d : Test (companion (diff f) k)) (s : Least (diff f) c)
    (w : toll K l.length*A ≤ (K+n)*B) (r : 2*B < (value f c).re) : B ≤ f n := by
  have t := finite_limit (sums h p q g e).of_norm d s
  obtain ⟨m,u,v⟩ := ((eventually_ge_atTop n).and (t.eventually (lt_mem_nhds r))).exists
  exact stable h p q g e w ⟨m,u,le_of_lt v⟩

end WilliamsSSE.Paper.Orbit
end
