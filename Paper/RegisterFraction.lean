import Paper.RegisterRatioSum

/-! # Entrywise rational coordinates and integer recovery -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}
variable {q u t : X → ℚ}
variable {D E : ∀ x, Matrix (I x) (J x) ℚ} {F : ∀ x, Matrix (J x) (K x) ℚ}

def Recorded (Γ : View X) {I J : X → Type} (A : ∀ x, Matrix (I x) (J x) ℚ) : Prop :=
  ∀ ⦃Y : Type⦄ (v : Y → X) (i : ∀ y, I (v y)) (j : ∀ y, J (v y)),
    Ratio (Γ.after v) (fun y => A (v y) (i y) (j y))

namespace Recorded

theorem get (p : Recorded Γ D) (i : ∀ x, I x) (j : ∀ x, J x) :
    Ratio Γ (fun x => D x (i x) (j x)) := p id i j

theorem after (p : Recorded Γ D) (v : Y → X) :
    Recorded (Γ.after v) (fun y => D (v y)) :=
  fun _ w i j => p (v ∘ w) i j

theorem congr (p : Recorded Γ D) (h : ∀ x, D x=E x) : Recorded Γ E := funext h ▸ p

theorem integer (h : Stored Γ U) :
    Recorded Γ (fun x => (U x).map (fun z => (z : ℚ))) :=
  fun _ v i j => .integer (h v i j)

theorem integral (p : Recorded Γ D) (h : ∀ x i j, D x i j=U x i j) : Stored Γ U :=
  fun _ v i j => (p v i j).integral fun _ => h _ _ _

theorem submatrix (p : Recorded Γ D) (i : ∀ x, K x → I x) (j : ∀ x, L x → J x) :
    Recorded Γ (fun x => (D x).submatrix (i x) (j x)) :=
  fun _ v r s => p v (fun y => i (v y) (r y)) (fun y => j (v y) (s y))

theorem mul [∀ x, Fintype (J x)] (p : Recorded Γ D) (r : Recorded Γ F)
    (t : Few Γ J) : Recorded Γ (fun x => D x*F x) := by
  intro Y v i j
  simp only [Matrix.mul_apply]
  exact Ratio.sumAny (I:=fun y => J (v y)) (t.after v) fun w k =>
    (p (v ∘ w) (fun z => i (w z)) k).mul (r (v ∘ w) k (fun z => j (w z)))

theorem div (h : Stored Γ U) (r : Brief Γ s) (k : ∀ x, s x≠0) :
    Recorded Γ (fun x => ((s x:ℚ)⁻¹) • (U x).map (fun z => (z:ℚ))) := by
  intro Y v i j
  exact (Ratio.div (h v i j) (r.after v) (fun _ => k _)).congr fun _ =>
    div_eq_inv_mul ..

end Recorded

end WilliamsSSE.Paper.Machine
end
