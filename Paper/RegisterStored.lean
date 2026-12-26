import Paper.RegisterReindex

/-! # Matrix operations on general finite types -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}

variable {m : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}

theorem Compact.store (p : Compact Γ A) (r : Short Γ m) (s : Short Γ n) :
    Stored Γ A := fun _ v i j => (p.after v).get (r.after v) (s.after v) i j

namespace Stored

theorem compact (p : Stored Γ A) (r : Short Γ m) (s : Short Γ n) :
    Compact Γ A := Compact.make r s (p (fun z : Grid m n => z.1.1) (fun z => z.1.2) (fun z => z.2))

theorem add (p : Stored Γ U) (q : Stored Γ V) : Stored Γ (fun x => U x+V x) :=
  fun _ v i j => (p v i j).add (q v i j)

theorem sub (p : Stored Γ U) (q : Stored Γ V) : Stored Γ (fun x => U x-V x) :=
  fun _ v i j => (p v i j).sub (q v i j)

theorem smul (p : Stored Γ U) (b : Brief Γ r) : Stored Γ (fun x => r x • U x) :=
  fun _ v i j => (b.after v).mul (p v i j)

theorem divide (p : Stored Γ U) (b : Brief Γ r) :
    Stored Γ (fun x => (U x).map (fun z => z/r x)) :=
  fun _ v i j => (p v i j).div (b.after v)

theorem transpose (p : Stored Γ U) : Stored Γ (fun x => (U x).transpose) :=
  fun _ v i j => p v j i

theorem mul [∀ x, Fintype (J x)] (p : Stored Γ U) (q : Stored Γ W) (t : Few Γ J) :
    Stored Γ (fun x => U x*W x) := by
  intro Y v i j
  simp only [Matrix.mul_apply]
  exact Brief.sumAny (I:=fun y => J (v y)) (t.after v) fun w k =>
    (p (v ∘ w) (fun z => i (w z)) k).mul (q (v ∘ w) k (fun z => j (w z)))

theorem one [∀ x, DecidableEq (I x)] : Stored Γ (fun x => (1 : Matrix (I x) (I x) ℤ)) := by
  refine small (Small.const 1) ?_
  intro x i j
  rw [Matrix.one_apply]
  split <;> decide

theorem zero : Stored Γ (fun x => (0 : Matrix (I x) (J x) ℤ)) :=
  fun _ _ _ _ => .lit 0

theorem split (P : X → Prop)
    (p : Stored (Γ.sub P) (fun x => U x)) (q : Stored (Γ.sub fun x => ¬ P x) (fun x => U x)) :
    Stored Γ U := by
  intro Y v i j
  exact Brief.split (fun y => P (v y))
    (p (fun y : {y // P (v y)} => ⟨v y.val,y.property⟩) (fun y => i y) (fun y => j y))
    (q (fun y : {y // ¬ P (v y)} => ⟨v y.val,y.property⟩) (fun y => i y) (fun y => j y))

end Stored

end WilliamsSSE.Paper.Machine
end
