import Paper.RegisterLinear

/-! # Reading an element from the matrix of a corner map -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open WilliamsSSE.Order (part)
variable {c : ∀ x, Basis (Fin (n x)) ℚ (part (e x))}
  {l : ∀ x, Basis (Fin (n x)) ℚ (part (f x))}
  {N M k : X → ℕ} {P : ∀ x, Local.Mat (n x)}
open Matrix

structure BasisData (Γ : View X) {E : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
    {s n : X → ℕ} (Λ : ∀ x, Subring (E x)) (o : ∀ x, Basis (Fin (s x)) ℚ (E x))
    (e : ∀ x, E x) (c : ∀ x, Basis (Fin (n x)) ℚ (part (e x))) (N : X → ℕ) : Prop where
  size : Short Γ n
  room : Small Γ.size N
  cap : Small Γ.size (fun x => Forms.cap (n x) (N x))
  basis : ∀ x, Corner.BasisSize (Λ x) (o x) (e x) (c x) (N x)

namespace BasisData

theorem marked (d : BasisData Γ Λ o e c N) (v : Y → X) (i : ∀ y, Fin (n (v y))) :
    Ratio (Γ.after v) (fun y => (c (v y)).repr (Corner.base (d.basis (v y)).fixed) (i y)) := by
  apply Ratio.fits (d.cap.after v)
  · intro y
    exact (d.basis _).basis.2 _ (d.basis (v y)).mem (i y)
  exact fun y => (d.basis _).marked (i y)

theorem column (d : BasisData Γ Λ o e c N) (v : Y → X) (i : ∀ y, Fin (n (v y))) :
    Coordinates (Γ.after v) (fun y => o (v y)) (fun y => (c (v y) (i y)).val) :=
  .limit (Λ:=fun y => (Λ (v y)).toAddSubgroup) (d.room.after v)
    (fun y => (d.basis (v y)).order) (fun y => (d.basis _).basis.1 (i y))
    (fun y => (d.basis _).entries (i y))

theorem image (a : BasisData Γ Λ o e c N) (b : BasisData Γ Λ o f l M) (p : Recorded Γ P) :
    Coordinates Γ o (fun x => Corner.readFrame (a.basis x).fixed (c x) (l x) (P x)) := by
  let u (x : X) (i : Fin (n x)) :=
    (P x *ᵥ (c x).repr (Corner.base (a.basis x).fixed)) i
  have h {Y : Type} (v : Y → X) (i : ∀ y, Fin (n (v y))) :
      Ratio (Γ.after v) (fun y => u (v y) (i y)) := by
    simp only [u,Matrix.mulVec,dotProduct]
    apply Ratio.sumFin (a.size.after v)
    intro Z t j
    exact (p (v ∘ t) (fun z => i (t z)) j).mul (a.marked (v ∘ t) j)
  refine (Coordinates.combine (a:=u) (b:=fun x i => (l x i).val)
    a.size h (fun v i => b.column v i)).congr ?_
  intro x
  rw [Corner.readFrame,Matrix.toLin_apply]
  exact (show (part (f x)).subtype (∑ i, u x i • l x i)= _ from by
    rw [map_sum];simp only [map_smul,Submodule.subtype_apply]).symm

end BasisData

end WilliamsSSE.Paper.Machine
end
