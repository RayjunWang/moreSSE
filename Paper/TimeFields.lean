import Paper.TimeAccess

/-! # Uniform bit bounds for a record with a polynomial number of fields -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open ShortLag (digits)
open Machine.Binary
open Finset
variable {m : X → ℕ} {u : ∀ x, Fin (m x) → ℕ}

theorem drop_at {k : ℕ} (s : Fin k → ℕ) (t : ℕ) (i : Fin k) :
    drop (encode s t) i.val = push (s i) (drop (encode s t) (i.val+1)) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [encode]
    cases i using Fin.cases with
    | zero => rw [Fin.val_zero,drop_push];rfl
    | succ i =>
      rw [Fin.val_succ,drop_push,drop_push]
      exact ih _ _

theorem small_encode (h : Tiny n m) (s : Small n a) (t : Small n f)
    (b : ∀ x i, u x i ≤ a x) :
    Small n (fun x => encode (u x) (f x)) := by
  have δ := (small_size s).add (Tiny.const 1)
  refine (((Tiny.const 3).mul (h.mul δ)).bound.mul (t.add (.const 1))).mono fun x => ?_
  refine Nat.le_trans (Nat.le_succ _) ((encode_bounds (u x) (f x)).2.trans ?_)
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_))
  calc
    _ ≤ ∑ _ : Fin (m x), ((a x).size+1) := by
      apply sum_le_sum
      intro i _
      have e := Nat.size_le_size (b x i)
      rw [digits_eq]
      split <;> omega
    _ = m x*((a x).size+1) := by simp

theorem series_bound (p : Brief Γ m) (q : Can Γ f)
    (w : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))},
      Index Δ i → Can Δ (fun y => u (v y) (i y))) :
    Small Γ.size fun x => encode (u x) (f x) := by
  obtain ⟨r,e⟩ := (w (origin p.can) (Query.slot p.can)).bound
  exact small_encode p.short (a:=fun x => 2^r.eval (Γ.size x)) ⟨r,fun _ => le_rfl⟩
    q.bound (fun x i => e ⟨x,i⟩)

end WilliamsSSE.Paper.Fast
end
