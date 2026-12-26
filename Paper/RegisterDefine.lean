import Paper.RegisterSum

/-! # Recovering an integer from a bounded specification -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset
variable {u : X → ℕ → ℕ} {S : X → ℕ → Prop}

theorem Can.describe (p : Can Γ a) (q : ∀ x, f x < a x)
    (h : Inspect Γ a S) (e : ∀ x i, i < a x → (S x i ↔ f x=i)) : Can Γ f := by
  refine (p.sum (u:=fun x i => i*bit (S x i)) ?_).congr ?_
  · exact fun v _ k t => k.mul (h v k t).can
  · intro x
    rw [sum_eq_single_of_mem (f x) (mem_range.mpr (q x))]
    · rw [bit_yes ((e x _ (q x)).mpr rfl),mul_one]
    · intro i hi t
      rw [bit_no (mt (e x _ (mem_range.mp hi)).mp (Ne.symm t)),mul_zero]

theorem Can.least (p : Can Γ a) (h : Inspect Γ a S) (q : ∀ x, f x < a x)
    (e : ∀ x, S x (f x)) (t : ∀ x i, S x i → f x ≤ i) : Can Γ f := by
  apply p.describe (S:=fun x i => S x i ∧ ∀ j < i, ¬ S x j) q
  · intro Y Δ v i k l
    refine (h v k l).and (k.all_lt ?_)
    intro Z Θ w j r b
    exact (h (v.comp w) r fun z => (b z).trans (l _)).not
  · intro x i _
    constructor
    · rintro ⟨g,w⟩
      exact le_antisymm (t _ _ g) (le_of_not_gt fun z => w _ z (e x))
    · rintro rfl
      exact ⟨e x,fun j l g => (t _ _ g).not_gt l⟩

theorem Can.supplied (e : ∀ x, f x ≤ a x) (p : Can Γ a)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → (∀ y, i y ≤ a (v y)) → Test Δ (fun y => f (v y) = i y)) : Can Γ f :=
  (p.add (.lit 1)).describe (S:=fun x i => f x=i)
    (fun x => Nat.lt_succ_of_le (e x))
    (fun v _ k t => h v k fun y => Nat.le_of_lt_succ (t y)) fun _ _ _ => Iff.rfl

theorem Can.polynomial (p : Can Γ a) (r : Polynomial ℕ) :
    Can Γ (fun x => r.eval (a x)) := by
  induction r using Polynomial.induction_on' with
  | add r s h k => exact (h.add k).congr fun x => (eval_add ..).symm
  | monomial k m =>
    have h : Can Γ (fun x => a x^k) := by
      clear m
      induction k with
      | zero => exact (Can.lit 1).congr fun _ => (pow_zero _).symm
      | succ n ih => exact (ih.mul p).congr fun _ => (pow_succ ..).symm
    exact ((Can.lit m).mul h).congr fun _ => by rw [eval_monomial]

end WilliamsSSE.Paper.Machine
end
