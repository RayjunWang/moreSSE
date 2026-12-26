import Paper.OrbitMass

/-! # Scalar observations and signed increments -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

variable {f : ℕ → ℝ}

def diff (f : ℕ → ℝ) : Seq := fun i => ↑(f (i+1)-f i)

def Rising (f : ℕ → ℝ) (N : ℕ) := ∀ i ≥ N, f i ≤ f (i+1)

theorem distance (f : ℕ → ℝ) (i n : ℕ) :
    |f (i+n)-f i| ≤ mass (diff f) i n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [last,← add_assoc,diff,Complex.norm_real,Real.norm_eq_abs,add_comm (mass ..)]
    exact (abs_sub_le _ (f (i+n)) _).trans (add_le_add le_rfl ih)

theorem initial (f : ℕ → ℝ) (N : ℕ) : -f N ≤ |f 0| + mass (diff f) 0 N := by
  have b := distance f 0 N
  rw [zero_add] at b
  linarith only [neg_le_abs (f 0),neg_le_abs (f N-f 0),b]

theorem Rising.total (p : Rising f N) (e : N ≤ i) (n : ℕ) :
    mass (diff f) i n = f (i+n)-f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [last,ih,diff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr (p _ (by omega))),← add_assoc]
    ring

theorem Rising.mono (p : Rising f N) (e : N ≤ i) (t : i ≤ j) : f i ≤ f j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [← sub_nonneg,← p.total e]
  exact nonneg _ _ _

end WilliamsSSE.Paper.Orbit
end
