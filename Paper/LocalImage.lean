import Paper.LocalShort

/-! # Lifting short witnesses with prescribed finite image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
open WilliamsSSE.Paper.Pivot
variable {a b t k m : ℕ} {A B : Forms.Square n}
variable {G C : Type} [Group G] [Group C] [Finite C] {π : G →* Mat n} {σ : G →* C}

def Projects (w : Option (Fin s) → ℤ) (Y : Tuple (Option (Fin s)) n)
    (π : G →* Mat n) : Prop := ∀ A, (∃ z, π z = A) ↔ ∃ B, Iso w Y Y A B

theorem selected (h : N = total n K d H) (x : Vertex H X) (y : Vertex H Y)
    (l : Captured w d K Y) (p : Projects w Y π)
    (q : route (links w d n N) X Y = some (P,Q))
    (u : Forms.Fits N t) (v : Forms.Fits d t) (σ : G →* C) (z : G) :
    ∃ j, σ j = σ z ∧ ∃ m ≤ budget (tuples s n N).length (Nat.card C),
      ∃ f : (Mat n)ˣ, (f:Mat n)=P*π j ∧ Frames.Through t m (uniform X) (uniform Y) f := by
  subst N
  have r : H ≤ total n K d H := by unfold total width envelope; omega
  obtain ⟨R,a⟩ := (p _).mp ⟨z,rfl⟩
  refine short u v (vertex r x) (vertex r y) q ?_ σ ((cleared l y y).mp a)
  intro A e
  obtain ⟨B,m,_,b⟩ := Routes.closed (reversible ..) e
  exact (p A).mpr ⟨B,read b.trail⟩

end WilliamsSSE.Paper.Local
end
