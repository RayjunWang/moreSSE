import Paper.ReadableLevel

/-! # A recurrence for arrays of long integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {u : X → ℕ → ℕ → ℕ} {D : X → ℕ → ℕ → Prop}
variable {c l : X → ℕ}

theorem Read.table (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (q : Can Γ b) (r : Can Γ c) (j : Can Γ f) (e : ∀ x, D x (a x) (f x))
    (s : ∀ x l i, l ≤ a x → D x l i → i < b x ∧ u x l i < 2^c x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l i : Y → ℕ},
      Can Δ l → Can Δ i → (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      Previous Δ l (fun y => D (v y)) (fun y => u (v y)) →
      Read Δ (fun y => u (v y) (l y) (i y))) :
    Read Γ (fun x => u x (a x) (f x)) := by
  refine Read.of_bounded r (fun x => (s x _ _ le_rfl (e x)).2) ?_
  intro Y Δ v k w g
  let F (y : Y) := u (v y)
  let G (y : Y) := D (v y)
  let B (y : Y) := c (v y)
  have z : ∀ y l i, l ≤ a (v y) → G y l i → i < b (v y) :=
    fun _ _ _ h j => (s _ _ _ h j).1
  have y₀ := (j.pull v).pair w
  refine (Can.table (u:=bitValue F) (D:=bitArea G B) (p.pull v) (t.pull v)
    y₀ ?_ (pair_area z (q.pull v).bound (r.pull v).bound) ?_).congr ?_
  · intro y
    simp only [bitArea,Nat.unpair_pair]
    exact ⟨e _,g y⟩
  · intro Z Θ m l i b₀ n₀ d l₀ prior
    have old : Previous Θ l (fun z => D (v (m z))) (fun z => u (v (m z))) := by
      apply previous ((r.pull v).pull m) _ prior
      exact fun z k _ e => (s _ _ _ ((Nat.sub_le _ _).trans (d z)) e).2
    exact (h (v.comp m) b₀ n₀.left d (fun z => (l₀ z).1) old).get n₀.right
  · intro y
    simp only [bitValue,Nat.unpair_pair]
    rfl

end WilliamsSSE.Paper.Machine
end
