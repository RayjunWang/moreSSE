import Paper.ReadableSignedSum

/-! # A common offset for signed table entries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {u : X → ℕ → ℕ → ℤ} {D : X → ℕ → ℕ → Prop} {c l : X → ℕ}

def PreviousZ (Γ : View X) (l : X → ℕ) (D : X → ℕ → ℕ → Prop) (u : X → ℕ → ℕ → ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ}, Can Δ i →
    (∀ y, 0 < l (v y)) → (∀ y, D (v y) (l (v y)-1) (i y)) →
    Signed Δ (fun y => u (v y) (l (v y)-1) (i y))

def shifted (c : X → ℕ) (u : X → ℕ → ℕ → ℤ) (x : X) (l i : ℕ) : ℕ :=
  (u x l i + ((2^c x:ℕ):ℤ)).toNat

theorem shift_back {z : ℤ} {n : ℕ} (e : z.natAbs < n) :
    ((z+(n:ℤ)).toNat:ℤ)-n=z := by omega

theorem Signed.table (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (q : Can Γ b) (r : Can Γ c) (j : Can Γ f) (e : ∀ x, D x (a x) (f x))
    (s : ∀ x l i, l ≤ a x → D x l i → i < b x ∧ (u x l i).natAbs < 2^c x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l i : Y → ℕ},
      Can Δ l → Can Δ i → (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      PreviousZ Δ l (fun y => D (v y)) (fun y => u (v y)) →
      Signed Δ (fun y => u (v y) (l y) (i y))) :
    Signed Γ (fun x => u x (a x) (f x)) := by
  suffices w : Read Γ (fun x => shifted c u x (a x) (f x)) from
    difference w r.twoPow fun x => shift_back (s x _ _ le_rfl (e x)).2
  refine Read.table (u:=shifted c u) p t q (r.add (.lit 1)) j e ?_ ?_
  · intro x l i z d
    obtain ⟨x₀,h₀⟩ := s x l i z d
    refine ⟨x₀,?_⟩
    unfold shifted
    rw [pow_succ]
    omega
  intro Y Δ v l i z d s₀ h₀ prior
  have g : PreviousZ Δ l (fun y => D (v y)) (fun y => u (v y)) := by
    intro Z Θ w k n b₀ e₀
    refine difference (prior w n b₀ e₀) (r.twoPow.pull (v.comp w)) ?_
    intro a
    exact shift_back (s _ _ _ ((Nat.sub_le _ _).trans (s₀ (w a))) (e₀ a)).2
  exact ((h v z d s₀ h₀ g).add (natural (r.twoPow.pull v))).pos

end WilliamsSSE.Paper.Machine
end
