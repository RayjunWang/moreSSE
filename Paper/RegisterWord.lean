import Paper.RegisterUniform
import Paper.MinorBits

/-! # Products of matrices on consecutive intervals -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix
abbrev Board (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
variable {u : ∀ x, ℕ → Board (n x)}

def word {r : ℕ} (v : ℕ → Board r) (k a : ℕ) :=
  ((List.range a).map fun i => v (k+i)).prod

section
variable {r : ℕ} (v : ℕ → Board r)

theorem word_zero (k : ℕ) : word v k 0=1 := by simp [word]
theorem word_one (k : ℕ) : word v k 1=v k := by simp [word]

theorem word_succ (k a : ℕ) : word v k (a+1) = word v k a*v (k+a) := by
  simp [word,List.range_succ]

theorem word_add (k a b : ℕ) : word v k (a+b) = word v k a*word v (k+a) b := by
  induction b with
  | zero => simp [word_zero]
  | succ b ih => rw [← add_assoc,word_succ,ih,word_succ,add_assoc k,mul_assoc]

theorem word_limit {b : ℕ} (g : ∀ i, Pivot.Small b (v i)) (k a : ℕ) :
    Pivot.Small ((r+b)*a) (word v k a) := by
  induction a with
  | zero => simpa [word_zero] using Pivot.unit r
  | succ a ih =>
    rw [word_succ]
    exact (ih.mul (g _)).weaken (by rw [Nat.mul_succ];omega)

def paddedWord (a : ℕ) (i : ℕ) : Board r := if i<a then v i else 1

theorem word_cut (a k : ℕ) :
    word (paddedWord v a) a k = 1 := by
  induction k with
  | zero => exact word_zero .. 
  | succ k ih => rw [word_succ,ih,paddedWord,if_neg (by omega),one_mul]

theorem word_prefix (a k : ℕ) (e : k≤a) :
    word (paddedWord v a) 0 k = word v 0 k := by
  induction k with
  | zero => rw [word_zero,word_zero]
  | succ k ih => rw [word_succ,word_succ,ih (by omega),paddedWord,if_pos (by omega)]

theorem word_padded (a : ℕ) :
    word (paddedWord v a) 0 (2^levels a) = word v 0 a := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (level_low a).le
  rw [e,word_add,zero_add,word_cut,word_prefix _ _ _ le_rfl,mul_one]

end

def Matrices (Γ : View X) (a : X → ℕ) {n : X → ℕ} (u : ∀ x, ℕ → Board (n x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ}, Can Δ i →
    (∀ y, i y<a (v y)) → Entries Δ fun y => u (v y) (i y)

end WilliamsSSE.Paper.Machine
end
