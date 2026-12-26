import Paper.JourneyRank

/-! # A comparison between the two computed nonsingular returns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
variable {i j : ℕ}

variable {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ}
  {H K : Board r} {P : Pivot.Z m r} {Q : Pivot.Z r m} {R : Pivot.Z n r} {S : Pivot.Z r n}
  {U : Pivot.Z m n} {V : Pivot.Z n m}
  {x y z w : SG.Vector (Prescription.compareLevel m)}

theorem price (a : Components.PrimitiveGraph A) (b : Components.PrimitiveGraph B)
    (o : Prescription.Admissible A B U)
    (h : Trip (ints A) H P Q x y i) (g : Trip (ints B) K R S z w j)
    (e : PositiveDelay.Signed (ints A) (ints B) U V l) (u : H.det≠0) (d : 0<l) :
    let v := Q*U*R
    let t := i+l+j
    let N := Prescription.compareLevel m
    Linear.Lifts A B U ↔
      (x + Stairs.bill (SG.rule N) H (Machine.ladder H v t) t) + w ∈ SG.group A N := by
  intro v t N
  have y := sequence (sequence h.pair.flip e) g.pair
  have c := Machine.ladder_word (SG.rule N) u y.forward y.first (by omega)
  have r := (h.out.join c).join g.back
  have f : P*(Q*U*R)*S = ints A^(i+j)*U := by
    rw [Matrix.mul_assoc Q,← Matrix.mul_assoc P,h.pair.first,Matrix.mul_assoc,
      Matrix.mul_assoc U,g.pair.first,← intertwine e.forward,← Matrix.mul_assoc,← pow_add]
  rw [f] at r
  exact (Linear.postpone (A:=A) (B:=B) (X:=U) (i+j)).symm.trans
    (Prescription.primitive_test a b (o.later _) r)

end Journey

end WilliamsSSE.Paper.Machine
end
