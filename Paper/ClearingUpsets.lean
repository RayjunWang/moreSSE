import Paper.ClearingRows

/-! # Principal upsets and matrix support -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

def Within (r : I → P) (H : Set P) (x : I → ℚ) : Prop :=
  ∀ i, r i ∉ H → x i = 0

def Supports (r : I → P) (s : J → P) (X : Matrix I J ℚ) : Prop :=
  ∀ i j, ¬r i ≤ s j → X i j = 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem supported : Supports r s (rat Z) ↔ Allowed r s Z := by
  simp [Supports,Williams.PositiveDelay.Allowed,rat]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Supports.maps (g : Supports r s X) {H : Set P} (u : IsUpperSet H)
    (v : Within r H x) : Within s H (x ᵥ* X) := by
  intro j hj
  apply Finset.sum_eq_zero
  intro i _
  by_cases e : r i ≤ s j
  · rw [v i (fun h => hj (u e h)),zero_mul]
  · change x i * X i j = 0
    rw [g i j e,mul_zero]

omit [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq J] in
theorem Supports.comp {T : Matrix J E ℚ} (g : Supports r s X) (f : Supports s l T) :
    Supports r l (X*T) := by
  intro i j e
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : r i ≤ s z
  · rw [f z j (fun t => e (h.trans t)),mul_zero]
  · rw [g i z h,zero_mul]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Supports.principal (g : Supports r s X) (i : I) :
    Within s (Set.Ici (r i)) (rowOf X i) := fun j h => g i j h

theorem Supports.pow (g : Supports r r π) (n : ℕ) : Supports r r (π^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro i j e
    exact Matrix.one_apply_ne (fun p => e (congrArg r p).le)
  | succ n ih => rw [pow_succ]; exact ih.comp g

theorem period_support (u : Linear.Frame A r q) : Supports r r (step A^q) := by
  rw [step,← rat_pow]
  exact supported.mpr u.fills.supp

end WilliamsSSE.Paper.Clearing
end
