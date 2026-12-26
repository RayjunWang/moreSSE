import Paper.SharpBinomial

/-! # A sharp period from one-coordinate finite differences -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sharp
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open WilliamsSSE.LocalTest WilliamsSSE.Differences Williams.StationaryTriangles
open LowPeriods
variable {j L h k : ℕ}

variable {G : Type} [AddCommGroup G] {f : ℕ → G}

theorem beyond_degree (hf : Small h f) (e : h ≤ k) :
    delta^[k] f = 0 := by
  have base : delta^[h] f = 0 := by
    funext i
    simpa only [by_size,card_univ,Fintype.card_fin,Pi.zero_apply] using hf i
  induction k, e using Nat.le_induction with
  | base => exact base
  | succ k _ ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i
    exact sub_self _

theorem shift_sum (f : ℕ → G) (n L : ℕ) :
    f (n+L) = ∑ k ∈ range (L+1), L.choose k • (delta^[k] f) n := by
  have e := shift_eq_sum_fwdDiff_iter 1 f L n
  rw [nsmul_one,Nat.cast_id] at e
  exact e

theorem shift (a : Sufficient j L) {g : ℕ → Fin j} [NeZero j]
    (hg : Small (j+1) g) (n : ℕ) : g (n+L) = g n := by
  rw [shift_sum g n L,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i _ ne
  by_cases e : i ≤ j
  · obtain ⟨t,d⟩ := a i (by omega) e
    have ann (x : Fin j) : j • x = 0 := by
      simpa only [Nat.card_fin] using (card_nsmul_eq_zero' (x:=x))
    rw [d,mul_smul,ann]
  rw [beyond_degree hg (by omega),Pi.zero_apply,smul_zero]

theorem same_remainder (a : Sufficient j L) [NeZero j] {g : ℕ → Fin j}
    (hg : Small (j+1) g) (n : ℕ) : g (n % L) = g n := by
  have e : ∀ x t, g (x + L*t) = g x := by
    intro x t
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,← Nat.add_assoc,shift a hg,ih]
  exact (e _ (n / L)).symm.trans (congrArg g (Nat.mod_add_div _ _))

end WilliamsSSE.Paper.Sharp
end
