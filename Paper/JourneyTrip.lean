import Paper.JourneyRegular

/-! # Simultaneous signed lag and two oriented chain costs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
open WilliamsSSE.Signed (Chain)
variable {N s : ℕ} {A : Board m} {B : Board n} {C : Board r}
  {P : Pivot.Z m n} {Q : Pivot.Z n m} {U : Pivot.Z n r} {V : Pivot.Z r n}
  {x y z w : SG.Vector N}

theorem sequence (h : PositiveDelay.Signed A B P Q k)
    (g : PositiveDelay.Signed B C U V l) :
    PositiveDelay.Signed A C (P*U) (V*Q) (k+l) where
  forward := by rw [← Matrix.mul_assoc,h.forward,Matrix.mul_assoc,g.forward,Matrix.mul_assoc]
  reverse := by rw [← Matrix.mul_assoc,g.reverse,Matrix.mul_assoc,h.reverse,Matrix.mul_assoc]
  first := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P,g.first,← intertwine h.forward,
      Matrix.mul_assoc,h.first,← pow_add,add_comm]
  second := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc V,h.second,← intertwine g.reverse,
      Matrix.mul_assoc,g.second,← pow_add]

structure Trip {m n N : ℕ} (A : Board m) (B : Board n)
    (P : Pivot.Z m n) (Q : Pivot.Z n m) (x y : SG.Vector N) (k : ℕ) : Prop where
  pair : PositiveDelay.Signed A B P Q k
  out : Chain (SG.rule N) A B P x
  back : Chain (SG.rule N) B A Q y

theorem Trip.join (a : Trip A B P Q x y k) (b : Trip B C U V z w l) :
    Trip A C (P*U) (V*Q) (x+z) (w+y) (k+l) :=
  ⟨sequence a.pair b.pair,a.out.join b.out,b.back.join a.back⟩

theorem Trip.one (A : Board m) : Trip (N:=N) A A 1 1 0 0 0 :=
  ⟨⟨by simp,by simp,by simp,by simp⟩,.nil _,.nil _⟩

theorem Trip.step (a : A = P*Q) (b : B = Q*P) :
    Trip A B P Q ((SG.rule N).cost P Q) ((SG.rule N).cost Q P) 1 :=
  ⟨⟨by rw [a,b,Matrix.mul_assoc],by rw [a,b,Matrix.mul_assoc],
    by rw [pow_one,a],by rw [pow_one,b]⟩,.step a b,.step b a⟩

theorem Trip.crop (e : n ≤ m) (B : Board n) :
    Trip (pad e e B) B (embed e) (B*(embed e)ᵀ)
      ((SG.rule N).cost (embed e) (B*(embed e)ᵀ))
      ((SG.rule N).cost (B*(embed e)ᵀ) (embed e)) 1 := by
  apply Trip.step
  · rw [pad,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,retract,Matrix.mul_one]

end Journey

end WilliamsSSE.Paper.Machine
end
