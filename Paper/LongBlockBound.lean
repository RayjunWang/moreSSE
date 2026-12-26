import Paper.LongEntropy

/-! # A quadratic language bound for the extremal examples -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Long
open Williams Williams.Components Williams.PositiveDelay Matrix Finset
open scoped Classical
variable {a h k t l : ℕ}


theorem shifted_entries {U : Matrix (V t) (V 0) ℕ} {W : Matrix (V 0) (V t) ℕ}
    (p : Lag (G t a h) base U W k) (n : ℕ) :
    G t a h ^ (n+k) = U * base ^ n * W ∧
    mass (G t a h ^ (n+k)) ≤ 9*mass U*mass W*(n+1)^2 := by
  have b : G t a h ^ (n+k) = U * base ^ n * W := by
    rw [← commute p.left,Matrix.mul_assoc,p.first,pow_add]
  refine ⟨b,?_⟩
  rw [b]
  calc
    _ ≤ mass U * mass (base^n) * mass W :=
      (mass_mul _ _).trans (Nat.mul_le_mul_right _ (mass_mul U _))
    _ ≤ mass U * (9*(n+1)^2) * mass W :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (base_growth _))
    _ = _ := by ring

theorem shifted_blocks (t a h : ℕ) (ha : 0 < a) (hh : 0 < h) :
    ∃ U W, Lag (G t a h) base U W (paths t a h) ∧
    ∀ n, (Language.blocks (G t a h) (n+paths t a h)).ncard ≤
        9*mass U*mass W*(n+1)^2 := by
  obtain ⟨U,W,p⟩ := (exact_paths t a h ha hh).2.1
  refine ⟨U,W,p,fun n => ?_⟩
  have b : 0 < n+paths t a h := by unfold paths; omega
  have w := (shifted_entries p n).2
  generalize n + paths t a h = d at *
  cases d with
  | zero => omega
  | succ d => rwa [Language.block_count (full (.inl ha))]

end WilliamsSSE.Paper.Words.Long
end
