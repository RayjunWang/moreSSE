import Paper.ReadableCompare

/-! # One procedure for all bits at all levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {u : X → ℕ → ℕ → ℕ} {D : X → ℕ → ℕ → Prop}
variable {c l : X → ℕ}

def Previous (Γ : View X) (l : X → ℕ) (D : X → ℕ → ℕ → Prop) (u : X → ℕ → ℕ → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ}, Can Δ i →
    (∀ y, 0 < l (v y)) → (∀ y, D (v y) (l (v y)-1) (i y)) →
    Read Δ (fun y => u (v y) (l (v y)-1) (i y))

def bitArea (D : X → ℕ → ℕ → Prop) (c : X → ℕ) (x : X) (j k : ℕ) :=
  D x j k.unpair.1 ∧ k.unpair.2 < c x

def bitValue (u : X → ℕ → ℕ → ℕ) (x : X) (j k : ℕ) :=
  digit (u x j k.unpair.1) k.unpair.2

theorem Read.of_bounded (r : Can Γ c) (v : ∀ x, f x<2^c x)
    (h : Scan Γ c (fun x k => digit (f x) k)) : Read Γ f := by
  refine ⟨⟨c,r,v⟩,?_⟩
  intro Y Δ w i p
  apply (p.lt (r.pull w)).branch
  · let j := Query.incl Δ (fun y => i y<c (w y))
    exact h (w.comp j) (p.pull j) fun y => y.property
  · refine (Can.lit 0).congr fun y => (digit_zero ?_).symm
    exact (v (w y.val)).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt y.property))

theorem previous (r : Can Γ c)
    (t : ∀ x k, 0 < l x → D x (l x-1) k → u x (l x-1) k < 2^c x)
    (h : Prior Γ l (bitArea D c) (bitValue u)) : Previous Γ l D u := by
  intro Y Δ v i p g j
  refine Read.of_bounded (r.pull v) (fun y => t _ _ (g y) (j y)) ?_
  intro Z Θ w k q z
  have a := (p.pull w).pair q
  refine (h (v.comp w) a (fun y => g (w y)) ?_).congr ?_
  · intro y
    simp only [bitArea,Nat.unpair_pair]
    exact ⟨j (w y),z y⟩
  · intro y
    simp only [bitValue,Nat.unpair_pair]
    rfl

theorem pair_le {i j a b : ℕ} (p : i < a) (q : j < b) : Nat.pair i j ≤ Nat.pair a b :=
  (Nat.pair_lt_pair_left _ p).le.trans (Nat.pair_lt_pair_right _ q).le

theorem pair_area (v : ∀ x j i, j≤a x → D x j i → i<b x)
    (p : Small Γ.size b) (q : Small Γ.size c) :
    ∃ g, Small Γ.size g ∧ ∀ x j i, j≤a x → bitArea D c x j i →
      i ≤ g x ∧ bitValue u x j i ≤ g x := by
  refine ⟨_,(p.pair q).add (.const 1),fun x j i t h => ?_⟩
  have z := pair_le (v _ _ _ t h.1) h.2
  rw [Nat.pair_unpair] at z
  exact ⟨z.trans (Nat.le_add_right ..),(digit_le _ _).trans (Nat.le_add_left ..)⟩

end WilliamsSSE.Paper.Machine
end
