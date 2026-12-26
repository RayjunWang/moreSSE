import Paper.NamedDecision
import Paper.PosLagTest

/-! # An input convention using only images of the stationary generators -/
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

def Generators (e : D B ≃ₗ[ℤ] D A) (X : ZMat m n) (c : ℕ) :=
  ∀ j, e (atLevel B 0 (Pi.single j 1))=atLevel A c (fun i => X i j)

theorem generators_iff (o : Ordered e) : Generators e X c ↔ Describes e.toLinearMap X c := by
  constructor
  · intro h
    have g : e.toLinearMap.comp (atLevel B 0) = (atLevel A c).comp (toLin' X) := by
      apply (Pi.basisFun ℤ (Fin n)).ext
      intro j
      simp only [LinearMap.comp_apply,toLin'_apply,Pi.basisFun_apply,mulVec_single_one]
      exact h j
    intro i x
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact LinearMap.congr_fun g x
    | succ i ih =>
      change e (atLevel B i x) = _ at ih
      change e _ = _
      rw [← time_at,o.1,ih,time_at,Nat.succ_add]
  intro h j
  have t := h 0 (Pi.single j 1)
  rw [Nat.zero_add,mulVec_single_one] at t
  exact t

theorem pull_back {F : D B →ₗ[ℤ] D A} (h : Models F U (c+k))
    (w : ints U = ints A^k * X) : Describes F X c := by
  intro i x
  rw [h i x,w,← Nat.add_assoc,← ints_pow,← mulVec_mulVec,raise_by]

/-- Raising the generator images by the order of the target system kills the
finite-level discrepancy in the time equation. -/
theorem advance {F : D B →ₗ[ℤ] D A} (h : Describes F X c) :
    ints A*(ints A^m * X) = ints A^m * X * ints B := by
  have eq (x : Column n) : atLevel A (0+c+1) ((ints A*X) *ᵥ x) =
      atLevel A (0+c+1) ((X*ints B) *ᵥ x) := by
    have ha := raise_by (A:=A) (0+c) 1 (X *ᵥ x)
    have hb := raise_by (A:=B) 0 1 x
    rw [pow_one] at ha hb
    rw [← mulVec_mulVec,← mulVec_mulVec,ha,← h 0 x,Nat.add_right_comm 0 c 1,
      ← h (0+1),hb]
  obtain ⟨l,g⟩ := signed_eventual _ eq
  have z := clear_left (show ints A^l * (ints A * X-X*ints B)=0 by
    rw [Matrix.mul_sub,g,sub_self]) (show Fintype.card (Fin m) ≤ m by simp)
  rw [Matrix.mul_sub,sub_eq_zero] at z
  rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,Matrix.mul_assoc,z]

end WilliamsSSE.Paper.Named
end
