import Paper.Stretch

/-!
# Selecting the length advice

The interval belonging to parameter n+1 can contain many lengths.
For any fixed family of randomized inverters a *single* length in this
interval suffices as advice. This selection need not be computable.
-/

set_option autoImplicit false

namespace SSEID

namespace Rates
open Filter

theorem poly_level {s : ℕ → ℕ} (a k : ℕ) (h : ∀ n, s n ≤ a * (n+1)^k) :
    Poly s := by
  refine ⟨k+1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop (a*2^k)] with n h1 h2
  calc
    _ ≤ a * (n+1)^k := h n
    _ ≤ a * (2*n)^k := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) _)
    _ = n^k * (a*2^k) := by ring
    _ ≤ n^k * n := Nat.mul_le_mul_left _ h2
    _ = _ := by rw [pow_succ]

theorem poly_extra : Poly (fun n => Stretch.extra (level n)) := by
  refine poly_level 29222 5 fun n => ?_
  let p := level n
  have hl : p.lam ≤ p.lam ^ 5 := by
    simpa using (Nat.pow_le_pow_right p.pos (show 1 ≤ 5 by decide))
  have ht : p.tau ≤ 2 * p.lam := by have := p.pos; unfold Params.tau; omega
  change Stretch.extra p ≤ 29222 * p.lam^5
  unfold Stretch.extra Params.k
  have := p.view_bounds.2
  omega

end Rates

namespace Endpoint
open Binding Rates Game Filter

def lengths (n : ℕ) := Finset.Ico (level n).threshold (level (n+1)).threshold

theorem lengths_nonempty (n : ℕ) : (lengths n).Nonempty :=
  ⟨_,Finset.mem_Ico.mpr ⟨le_rfl,Params.threshold_strict (Nat.lt_succ_self _)⟩⟩

theorem eligible {n N : ℕ} (h : N ∈ lengths n) : (level 0).threshold ≤ N := by
  have hN := (Finset.mem_Ico.mp h).1
  cases n with
  | zero => exact hN
  | succ n =>
    exact le_trans (Params.threshold_strict (p:=level 0) (p':=level (n+1))
      (Nat.succ_lt_succ (Nat.succ_pos _))).le hN

theorem selected {n N : ℕ} (h : N ∈ lengths n) : levelIndex N = n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
  have hm := maximal hl
  change n+1 ≤ levelIndex N+1 at hm
  have hf := fits (eligible h)
  have hl' : levelIndex N ≤ n := by
    by_contra! hc
    have he : (level (n+1)).threshold ≤ (parameter N).threshold := by
      rcases (show n+1 ≤ levelIndex N from hc).eq_or_lt with h'|h'
      · rw [h']; exact le_rfl
      · exact (Params.threshold_strict (Nat.succ_lt_succ h')).le
    exact hu.not_ge (he.trans hf)
  omega

theorem contains {N : ℕ} (h : (level 0).threshold ≤ N) :
    N ∈ lengths (levelIndex N) :=
  Finset.mem_Ico.mpr ⟨fits h,below_next N⟩

theorem poly_advice {a : ℕ → ℕ} (ha : ∀ n, a n ∈ lengths n) : Poly a := by
  refine poly_level (357*8) 3 fun n => ?_
  calc
    a n ≤ (level (n+1)).threshold := (Finset.mem_Ico.mp (ha n)).2.le
    _ ≤ 357 * (n+1+1)^3 := (level (n+1)).threshold_bounds.2
    _ ≤ 357 * (2*(n+1))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by ring

variable {R : ℕ → Type} [∀ N, Fintype (R N)]
variable (I : ∀ N, Vec N → R N → Vec N)

theorem advice_inversion {n N : ℕ} (h : N ∈ lengths n) :
    inverseSuccess N (I N) ≤ wordSuccess (level n) N (Finset.mem_Ico.mp h).1 (I N) := by
  have h' := inversion_bound N (eligible h) (I N)
  have he : parameter N = level n := congrArg level (selected h)
  have heq (p : Params) (hp : p.threshold ≤ N) (hpl : p = level n) :
      wordSuccess p N hp (I N) =
        wordSuccess (level n) N (Finset.mem_Ico.mp h).1 (I N) := by
    subst p
    rfl
  exact h'.trans_eq (heq _ (fits (eligible h)) he)

/-- One length for each parameter, with a word success probability that
simultaneously dominates inversion at every length defining that parameter. -/
theorem advice :
    ∃ a : ℕ → ℕ, ∃ ha : ∀ n, a n ∈ lengths n,
      Poly a ∧ ∀ n N, N ∈ lengths n →
        inverseSuccess N (I N) ≤
          wordSuccess (level n) (a n) (Finset.mem_Ico.mp (ha n)).1 (I (a n)) := by
  choose a ha hmax using (fun n => Finset.exists_max_image (lengths n)
    (fun N => inverseSuccess N (I N)) (lengths_nonempty n))
  exact ⟨a,ha,poly_advice ha,fun n N h => (hmax n N h).trans (advice_inversion I (ha n))⟩

theorem inversion_negligible
    (h : ∀ (a : ℕ → ℕ) (ha : ∀ n, a n ∈ lengths n), Poly a →
      Negligible (fun n => (wordSuccess (level n) (a n)
        (Finset.mem_Ico.mp (ha n)).1 (I (a n)) : ℝ))) :
    Negligible (fun N => (inverseSuccess N (I N) : ℝ)) := by
  obtain ⟨a,ha,hp,hb⟩ := advice I
  refine (padding (h a ha hp)).of_le (fun N => Rat.cast_nonneg.mpr ?_) ?_
  · exact avg_nonneg fun _ => avg_nonneg fun _ => (hit_bounds _).1
  · exact (eventually_ge_atTop (level 0).threshold).mono fun N hN =>
      Rat.cast_le.mpr (hb _ N (contains hN))

end Endpoint
end SSEID
