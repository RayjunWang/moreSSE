import Paper.SeedScale

/-! # Polynomial bounds and negligible error at all lengths -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Filter

theorem index_poly {s : ℕ → ℕ} (h : Poly s) : Poly fun m => s (index m) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [limit_index.eventually hk] with m hm
  exact hm.trans (Nat.pow_le_pow_left (index_le m) _)

theorem index_small {v : ℕ → ℝ} (h : Negligible v) : Negligible fun m => v (index m) := by
  refine (negligible_iff (fun m => h.1 (index m))).mpr ?_
  intro k hk
  obtain ⟨d,hd⟩ := poly_next
  have q := (negligible_iff h.1).mp h ((d+1)*k) (Nat.mul_pos (Nat.succ_pos _) hk)
  filter_upwards [limit_index.eventually hd,limit_index.eventually q] with m hm hx
  have h₁ : m+1 ≤ (index m + 1)^(d+1) :=
    (Nat.le_trans (upper m) hm).trans
      ((Nat.pow_le_pow_left (Nat.le_succ (index m)) d).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
  have h₂ : (m:ℝ)+1 ≤ ((index m : ℝ)+1)^(d+1) := by exact_mod_cast h₁
  refine hx.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) h₂ _

theorem advice_poly {a : ℕ → ℕ} (h : ∀ n, a n ∈ interval n) :
    Poly a ∧ ∀ n, n ≤ a n :=
  ⟨poly_next.of_bound (fun n => (mem_Ico.mp (h n)).2.le),
    fun n => (grows n).le.trans (mem_Ico.mp (h n)).1⟩

theorem by_advice {u : ℕ → ℝ} (p : ∀ n, 0 ≤ u n)
    (h : ∀ a : ℕ → ℕ, (∀ n, a n ∈ interval n) → Negligible (fun n => u (a n))) :
    Negligible u := by
  choose a ha hm using fun n =>
    exists_max_image (interval n) u ⟨_,start_mem n⟩
  refine (index_small (h a ha)).of_le p ?_
  filter_upwards [eventually_ge_atTop (budgetLen 0)] with m h₀
  exact hm (index m) m (member h₀)

end SSEID.Hill
end
