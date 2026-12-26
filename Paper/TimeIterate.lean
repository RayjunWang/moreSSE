import Paper.TimeEncode

/-! # Induction on bounded states with polynomial-length encodings -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

theorem Brief.iterate {u : X → ℕ → ℕ} (p : Brief Γ a)
    (q : Can Γ fun x => u x 0)
    (b : ∀ {Y : Type} (o : Y → X) (j : Y → ℕ), (∀ y, j y ≤ a (o y)) →
      Small (Γ.size ∘ o) fun y => u (o y) (j y))
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Brief Δ i → (∀ y, i y < a (v y)) → Can Δ (fun y => u (v y) (i y)) →
      Can Δ (fun y => u (v y) (i y+1))) : Can Γ (fun x => u x (a x)) := by
  let U := Positions (fun x => a x+1)
  obtain ⟨P,h⟩ := b (fun z : U => z.1) (fun z => z.2.val) fun z => Nat.le_of_lt_succ z.2.isLt
  refine p.can.fold p.short q ⟨fun x => 2^P.eval (Γ.size x),⟨P,fun _ => le_rfl⟩,?_⟩ ?_
  · exact fun x i e => h ⟨x,i,Nat.lt_succ_of_le e⟩
  intro Y Δ v i k t r
  exact s v ⟨k,(p.short.pull v).mono fun y => (t y).le⟩ t r

theorem tiny_envelope {m : X → ℕ} {u : ∀ x, Fin (m x) → ℕ}
    (q : Small (fun z : Positions m => n z.1) (fun z => u z.1 z.2)) :
    ∃ a, Small n a ∧ ∀ x i, u x i ≤ a x := by
  obtain ⟨P,h⟩ := q
  exact ⟨_,⟨P,fun _ => le_rfl⟩,fun x i => h ⟨x,i⟩⟩

theorem short_width {m : X → ℕ} {u : ∀ x, Fin (m x) → ℕ}
    (q : Small (fun z : Positions m => n z.1) (fun z => u z.1 z.2)) :
    ∃ a, Tiny n a ∧ ∀ x i, u x i ≤ 2^a x := by
  obtain ⟨P,h⟩ := q
  exact ⟨_,⟨P,fun _ => le_rfl⟩,fun x i => h ⟨x,i⟩⟩

end WilliamsSSE.Paper.Fast
end
