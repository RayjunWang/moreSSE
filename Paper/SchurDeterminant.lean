import Paper.SchurAction
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The determinant of an indexed pivot step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots
open Matrix
variable {n : ℕ}

def cut (M : Table R) (X : Fin n → ℕ) : Matrix (Fin n) (Fin n) R :=
  of fun i j => M (X i) (X j)

def oneMore (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩|j) <;> simp
  right_inv := by intro i;cases i using Fin.cases <;> simp

def corner (a : R) : Matrix Unit Unit R := of fun _ _ => a

theorem det_cut (X : Fin (n+1) → ℕ) (g : aug h (M (X 0) (X 0))=1) :
    (cut M X).det=M (X 0) (X 0)*(cut (eliminate M (X 0)) (X ∘ Fin.succ)).det := by
  let a := M (X 0) (X 0)
  let r := recip a
  let B : Matrix Unit (Fin n) (RingAt N) := of fun _ j => M (X 0) (X j.succ)
  let C : Matrix (Fin n) Unit (RingAt N) := of fun i _ => M (X i.succ) (X 0)
  let D := cut M (X ∘ Fin.succ)
  have v : a*r=1 := reciprocal g
  let inst : Invertible (corner a) :=
    ⟨corner r, by ext ⟨⟩ ⟨⟩;simp [corner,Matrix.mul_apply,mul_comm r,v],
      by ext ⟨⟩ ⟨⟩;simp [corner,Matrix.mul_apply,v]⟩
  have e : (cut M X).submatrix (oneMore n) (oneMore n)=
      fromBlocks (corner a) B C D := by
    ext (i|i) (j|j) <;> rfl
  have t : D-C*⅟(corner a)*B=cut (eliminate M (X 0)) (X ∘ Fin.succ) := by
    change D-C*corner r*B=_
    ext i j
    simp [D,B,C,Matrix.mul_apply,corner,cut,eliminate,left,r,a]
  rw [← Matrix.det_submatrix_equiv_self (oneMore n),e,det_fromBlocks₁₁,t,
    Matrix.det_unique]
  rfl

theorem product_det (X : Fin n → ℕ) (g : Admits h (List.ofFn X) M) :
    (cut M X).det*inverseDet (List.ofFn X) M=1 := by
  induction n generalizing M with
  | zero => simp [inverseDet]
  | succ n ih =>
    rw [List.ofFn_succ,Admits] at g
    rw [List.ofFn_succ,inverseDet,det_cut X g.1,mul_assoc,← mul_assoc _ (inverseDet _ _),
      Function.comp_def,ih _ g.2,one_mul,reciprocal g.1]

end WilliamsSSE.Paper.SchurLift
end
