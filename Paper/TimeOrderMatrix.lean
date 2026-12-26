import Paper.TimeSuborder

/-! # Access to matrices on finite ordered sets via their numbered arrays -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams Williams.PositiveDelay
open Recognize (labels)
namespace Reduction
variable {I J K : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
  [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] [∀ x, Fintype (K x)] [∀ x, LinearOrder (K x)]
  {i j : ∀ x, I x} {o : ∀ x, J x} {P : ∀ x, I x → Prop}
variable {m k l : X → ℕ} {A : ∀ x, Matrix (I x) (I x) ℕ}
  {B : ∀ x, Matrix (J x) (J x) ℕ} {U T : ∀ x, Matrix (I x) (J x) ℤ}
  {F : ∀ x, Matrix (I x) (I x) ℤ} {V : ∀ x, Matrix (J x) (K x) ℤ}

def array {L M : Type} [Fintype L] [Fintype M] [LinearOrder L] [LinearOrder M]
    (F : Matrix L M ℤ) := F.submatrix (labels L) (labels M)

def Access (Γ : View X) {I J : X → Type} [∀ x, Fintype (I x)] [∀ x, LinearOrder (I x)]
    [∀ x, Fintype (J x)] [∀ x, LinearOrder (J x)] (U : ∀ x, Matrix (I x) (J x) ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)} {j : ∀ y, J (v y)},
    Vertex Δ i → Vertex Δ j → Signed Δ (fun y => U (v y) (i y) (j y))

namespace Access

theorem pull (p : Access Γ U) (v : Query Δ Γ) : Access Δ fun y => U (v y) := by
  intro Z Θ w i j a b
  exact p (v.comp w) a b

theorem get (p : Access Γ U) (a : Vertex Γ i) (b : Vertex Γ o) :
    Signed Γ (fun x => U x (i x) (o x)) := p (.id _) a b

theorem congr (p : Access Γ U) (h : ∀ x, U x=T x) : Access Γ T := funext h ▸ p

theorem numbered (p : Access Γ U) : Entries Γ fun x => array (U x) := by
  intro Y Δ v i j a b
  exact p v (.label a) (.label b)

theorem ofNumbered (p : Entries Γ fun x => array (U x)) : Access Γ U := by
  intro Y Δ v i j a b
  exact (p v a.index b.index).congr fun _ => by simp [array]

theorem ofFin {W : ∀ x, Pivot.Z (m x) (n x)} (p : Entries Γ W) : Access Γ W := by
  intro Y Δ v i j a b
  exact p v a.fin b.fin

theorem mul (p : Access Γ U) (q : Access Γ V) (s : OrderSize Γ J) :
    Access Γ fun x => U x*V x := by
  apply ofNumbered
  exact (p.numbered.mul q.numbered s.brief).congr fun _ => Matrix.submatrix_mul_equiv ..

theorem pow (p : Access Γ F) (d : Brief Γ k) (r : OrderSize Γ I) :
    Access Γ fun x => F x^k x := by
  apply ofNumbered
  refine (p.numbered.pow d r.brief).congr fun x => ?_
  unfold array
  induction k x with
  | zero => rw [pow_zero,pow_zero,Matrix.submatrix_one_equiv]
  | succ t ih => rw [pow_succ,pow_succ,ih,Matrix.submatrix_mul_equiv]

theorem natPower (p : Access Γ fun x => ints (A x)) (d : Brief Γ k) (r : OrderSize Γ I) :
    Access Γ fun x => ints (A x ^ k x) :=
  (p.pow d r).congr fun _ => (ints_pow ..).symm

end Access

end Reduction

end WilliamsSSE.Paper.Fast
end
