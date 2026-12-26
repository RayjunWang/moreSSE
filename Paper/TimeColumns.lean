import Paper.TimeGrid

/-! # Reading columns and multiplying by a vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset
variable {I J : X → Type}
variable {m : X → ℕ}

theorem Values.dot {u v : ∀ x, Fin (n x) → ℤ} (p : Values Γ u) (q : Values Γ v)
    (r : Brief Γ n) : Signed Γ (fun x => u x ⬝ᵥ v x) :=
  Column.dot (D:=Labels.standard r) (r:=u) (s:=v) p q

theorem Entries.column {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    {i : ∀ x, Fin (n x)} (p : Entries Γ A) (q : Index Γ i) :
    Values Γ (fun x => (A x).col (i x)) := by
  intro Y Δ v j r
  exact p v r (q.pull v)

theorem Entries.applyVec {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    {u : ∀ x, Fin (n x) → ℤ} (p : Entries Γ A) (q : Values Γ u) (r : Brief Γ n) :
    Values Γ (fun x => A x *ᵥ u x) := by
  intro Y Δ v i c
  exact ((p.pull v).rowAt c).dot (q.pull v) (r.pull v)

end WilliamsSSE.Paper.Fast
end
