import Paper.AddressClock

/-! # Magnitudes of all partial sums needed to test a candidate -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}
open Search
variable {d δ : ℕ} {w : Option (Fin s) → ℤ} {P Q : Local.Mat n}

variable {M H : ℕ}

theorem partial_sum [Fintype α] {f g : α → ℤ} (p : ∀ i, |f i| ≤ (M:ℤ))
    (q : ∀ i, |g i| ≤ (H:ℤ)) (a : Finset α) :
    |∑ i ∈ a, f i * g i| ≤ ((Fintype.card α * (M*H) : ℕ):ℤ) := by
  calc
    _ ≤ ∑ i ∈ a, |f i * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ a, (M:ℤ) * H := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (p _) (q _) (abs_nonneg _) (by positivity)
    _ = (a.card:ℤ) * ((M:ℤ)*H) := by simp
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ a) (by positivity)

theorem product (p : Within M A) (q : Within H B) :
    Within (n * (M*H)) (A*B) := by
  intro i j
  rw [Matrix.mul_apply]
  simpa only [Fintype.card_fin] using partial_sum (p i) (g:=fun k => B k j)
    (fun k => q k j) Finset.univ

theorem digits (p : 0 < d) (w : Option (Fin s) → ℤ) (i : Option (Fin s)) :
    |reduce d w i| ≤ (d:ℤ) := by
  have v : 0 < (d:ℤ) := by exact_mod_cast p
  rw [reduce,abs_of_nonneg (Int.emod_nonneg _ v.ne')]
  exact (Int.emod_lt_of_pos _ v).le

theorem clock_size (p : 0 < d) (h : Vertex N X) (w : Option (Fin s) → ℤ) :
    Within ((s+1)*(d*N)) (Local.value (reduce d w) X) := by
  intro i j
  simp only [Local.value,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  simpa only [Fintype.card_option,Fintype.card_fin] using partial_sum (digits p w)
    (g:=fun k => X k i j) (fun k => h k i j) Finset.univ

theorem congruence_size (p : 0 < d) (h : Vertex N X)
    (b : Within N B) (w : Option (Fin s) → ℤ) :
    Within (n*(N*((s+1)*(d*N)))) (B * Local.value (reduce d w) X) :=
  product b (clock_size p h w)

end WilliamsSSE.Paper.Address
