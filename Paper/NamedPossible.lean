import Paper.NamedGenerator

/-! # Ordered stationary maps pass the integer lag test after the raise -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}
open Williams.LagSearch (Box value normal_pair limit anyYes any_iff)

theorem signed_power {T : ZMat m n} (e : ints A*T=T*ints B) (n : ℕ) :
    ints A^n * T=T * ints B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← pow_succ]

theorem possible (o : Ordered e) (h : Describes e.toLinearMap X c) :
    PosLag.Possible A B (ints A^m * X) := by
  obtain ⟨x,w⟩ := o.representative
  have g : Describes e.toLinearMap (ints x.U) x.a := w
  obtain ⟨i,j,_,q⟩ := (Describes.eq_iff (h.raise m) g).mp rfl
  have p := (x.lag.flip.delay j).flip.delay 1
  refine ⟨i,_,?_,_,_,p,?_⟩
  · omega
  rw [ints_mul,ints_pow,← q,signed_power (advance h)]

end WilliamsSSE.Paper.Named
end
