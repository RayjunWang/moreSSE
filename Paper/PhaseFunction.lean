import Paper.PhaseShort
import Paper.TimePathTest
import Paper.TimeSup

/-! # Evaluating the period in the bounded-time model -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseOrder
open Matrix Williams Williams.PositiveDelay
open Finset
open Fast
variable {X : Type} {Γ : Fast.View X}
  {a b n d L : X → ℕ} {A : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {i j : ∀ x, Fin (n x)}

theorem access_period (p : Entries Γ fun x => ints (A x)) (m : Brief Γ n) (s : Index Γ i) :
    Brief Γ (fun x => period (A x) (i x)) := by
  classical
  unfold period
  apply (m.order.add (.lit 1)).maximum
  intro Y Δ v f r _
  unfold dividesAt
  let h := ((m.order.mul m.order).add (.lit 1)).pull v
  apply h.all_lt
  intro Z Θ w k t b
  have u : Brief Θ k := ⟨t,(h.short.pull w).mono (fun x => (b x).le)⟩
  have a := s.pull (v.comp w)
  have e := ((p.pull (v.comp w)).natPower u (m.pull (v.comp w))).pathPositive a a
  exact e.imp ((r.pull w).dvd t)

theorem access_gcd (p : Brief Γ a) (q : Brief Γ b) (e : ∀ x, 0<a x) :
    Brief Γ fun x => Nat.gcd (a x) (b x) := by
  let S (x : X) (k : ℕ) := k ∣ a x ∧ k ∣ b x
  have h : Inspect Γ (fun x => a x+1) S := by
    intro Y Δ v k u _
    exact (u.dvd (p.can.pull v)).and (u.dvd (q.can.pull v))
  refine ((p.add (.lit 1)).maximum h).congr ?_
  intro x
  apply le_antisymm
  · apply Finset.sup_le
    intro i u
    obtain ⟨u₁,u₂⟩ := (Finset.mem_filter.mp u).2
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (e x)) (Nat.dvd_gcd u₁ u₂)
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.gcd_le_left _ (e x))),
      Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩)

end WilliamsSSE.Paper.PhaseOrder
end
