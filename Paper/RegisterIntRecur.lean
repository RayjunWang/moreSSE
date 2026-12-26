import Paper.RegisterSelect

/-! # A scalar recurrence for signed integers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℤ}
open Finset

theorem Signed.recur (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (r : Can Γ b) (e : ∀ x j, j≤a x → (u x j).natAbs < 2^b x)
    (s : Signed Γ (fun x => u x 0))
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Can Δ l → (∀ y, l y < a (v y)) → Signed Δ (fun y => u (v y) (l y)) →
      Signed Δ (fun y => u (v y) (l y+1))) :
    Signed Γ (fun x => u x (a x)) := by
  refine Signed.table (u:=fun x j _ => u x j) (D:=fun _ _ i => i=0)
    p t (.lit 1) r (.lit 0) (fun _ => rfl) (fun x j i t z => ⟨z ▸ Nat.zero_lt_one,e _ _ t⟩) ?_
  intro Y Δ v l i b₀ _ d _ prior
  apply Signed.branch b₀.zero
  · let w := Query.incl Δ fun y => l y=0
    exact (s.pull (v.comp w)).congr fun y => congrArg (u (v y)) y.property.symm
  · let w := Query.incl Δ fun y => l y≠0
    have g (y) : 0<l (w y) := Nat.pos_of_ne_zero y.property
    have j := (b₀.pull w).sub (.lit 1)
    have z := prior w (.lit 0) g (fun _ => rfl)
    refine (h (v.comp w) j (fun y => ?_) z).congr fun y =>
      congrArg (u (v y)) (Nat.sub_add_cancel (g y))
    change l (w y)-1 < a (v (w y))
    have := g y
    have := d (w y)
    omega

end WilliamsSSE.Paper.Machine
end
