import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite experiments

A test is evaluated by its rational probability of acceptance. Each mean
is over a specified finite uniform coin space. Nested means draw independent
coins, allowing subsequent messages to depend on earlier outcomes.
-/
set_option autoImplicit false
namespace SSEID.Game

open scoped BigOperators
open Finset

variable {A B : Type}

def test (f : A → ℚ) : Prop := ∀ a, 0 ≤ f a ∧ f a ≤ 1

noncomputable def hit (P : Prop) : ℚ := by classical exact if P then 1 else 0

theorem hit_pos {P : Prop} (h : P) : hit P = 1 := by simp [hit,h]
theorem hit_neg {P : Prop} (h : ¬P) : hit P = 0 := by simp [hit,h]
theorem hit_bounds (P : Prop) : 0 ≤ hit P ∧ hit P ≤ 1 := by
  by_cases h : P
  · rw [hit_pos h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [hit_neg h]; exact ⟨le_rfl, zero_le_one⟩

variable [Fintype A] [Fintype B]

def avg (f : A → ℚ) : ℚ := 𝔼 i, f i

theorem avg_value (f : A → ℚ) :
    avg f = (∑ i, f i) / (Fintype.card A : ℚ) :=
  Fintype.expect_eq_sum_div_card f

theorem avg_congr {f g : A → ℚ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_equiv (e : A ≃ B) (f : A → ℚ) (g : B → ℚ)
    (h : ∀ a, f a = g (e a)) : avg f = avg g :=
  Fintype.expect_equiv e f g h

theorem avg_perm (e : A ≃ A) (f : A → ℚ) : avg (fun a => f (e a)) = avg f :=
  avg_equiv e _ f (fun _ => rfl)

theorem avg_swap (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) :=
  Finset.expect_comm _ _ _

theorem avg_pair (f : A × B → ℚ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  unfold avg
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem avg_add (f g : A → ℚ) :
    avg (fun a => f a + g a) = avg f + avg g :=
  Finset.expect_add_distrib _ _ _

theorem avg_sub (f g : A → ℚ) :
    avg (fun a => f a - g a) = avg f - avg g :=
  Finset.expect_sub_distrib _ _ _

theorem avg_mul (c : ℚ) (f : A → ℚ) :
    avg (fun a => c * f a) = c * avg f :=
  (Finset.mul_expect _ _ _).symm

theorem avg_le {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  Finset.expect_le_expect (fun a _ => h a)

theorem avg_nonneg {f : A → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  Finset.expect_nonneg (fun a _ => h a)

theorem avg_four (f : Fin 4 → ℚ) :
    avg f = (f 0 + f 1 + f 2 + f 3)/4 := by
  rw [avg_value, Fin.sum_univ_four,Fintype.card_fin]
  norm_num

theorem avg_hit (P : A → Prop) [Fintype {a // P a}] :
    avg (fun a => hit (P a)) = Fintype.card {a // P a} / (Fintype.card A : ℚ) := by
  classical
  rw [avg_value,Fintype.card_subtype]
  simp [hit]

variable [Nonempty A]

theorem avg_const (c : ℚ) : avg (fun _ : A => c) = c := Fintype.expect_const c

theorem avg_range {f : A → ℚ} (h : test f) : 0 ≤ avg f ∧ avg f ≤ 1 :=
  ⟨avg_nonneg (fun a => (h a).1),
    (avg_le (g:=fun _ => 1) (fun a => (h a).2)).trans_eq (avg_const _)⟩

theorem avg_bound {f : A → ℚ} {c : ℚ} (h : ∀ a, f a ≤ c) : avg f ≤ c :=
  (avg_le (g:=fun _ => c) h).trans_eq (avg_const _)

theorem avg_abs {f : A → ℚ} {c : ℚ} (h : ∀ a, |f a| ≤ c) : |avg f| ≤ c :=
  (Finset.abs_expect_le _ f).trans (avg_bound h)

theorem avg_gap {f g : A → ℚ} {c : ℚ} (h : ∀ a, |f a - g a| ≤ c) :
    |avg f - avg g| ≤ c := by
  rw [← avg_sub]
  exact avg_abs h

theorem gap_triangle {x y z a b : ℚ} (h₁ : |x-y| ≤ a) (h₂ : |y-z| ≤ b) :
    |x-z| ≤ a+b := (abs_sub_le _ y _).trans (add_le_add h₁ h₂)

end SSEID.Game
