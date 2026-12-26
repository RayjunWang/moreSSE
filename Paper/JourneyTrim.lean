import Paper.JourneyPrimitive

/-! # One bounded nonnegative step deletes any transient vertex -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
open Prescription (slope offset height Growth)
variable {c : ℕ}

variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}

theorem remove (p : r ≤ m) (q : k ≤ m) (e : Fin r ≃ I)
    (a : Growth A (slope m c) (offset m c j)) (u : j≤m)
    (i : I) (f : Fin k ≃ Other i) (v : i ∈ transient (ints A)) :
    Route True (height m c) (pad p p (ints (A.submatrix e e)))
      (pad q q (ints ((lastFactor A i * firstFactor A i).submatrix f f))) := by
  let R := (firstFactor A i).submatrix e f
  let S := (lastFactor A i).submatrix f e
  have y : offset m c j+slope m c+1 ≤ height m c := by
    have l := Nat.mul_le_mul_left (slope m c+2) u
    unfold height offset
    omega
  have g : Pivot.Small (height m c) (ints R) := fun x z => (a.first i).weaken y (e x) (f z)
  have h : Pivot.Small (height m c) (ints S) := fun x z => (a.last i).weaken y (f x) (e z)
  have t := Route.step (p:=True) p q g h (fun _ => ⟨good_ints _,good_ints _⟩)
  unfold R S at t
  rwa [← ints_mul,← ints_mul,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    factors v] at t

theorem trim (p : r ≤ m) (e : Fin r ≃ I)
    (a : Growth A (slope m c) (offset m c j)) (u : r+j≤m) :
    ∃ k, ∃ q : k ≤ m, ∃ D : Matrix (Fin k) (Fin k) ℕ, Components.Recurrent D ∧
      Route True (height m c) (pad p p (ints (A.submatrix e e))) (pad q q (ints D)) := by
  induction r using Nat.strong_induction_on generalizing I j with
  | h r ih =>
    by_cases t : (transient (ints A)).Nonempty
    · obtain ⟨i,v⟩ := t
      let k := Fintype.card (Other i)
      let f := (Fintype.equivFin (Other i)).symm
      have l : k<r := by
        have h : k < Fintype.card I :=
          Fintype.card_subtype_lt (p:=fun x => x≠i) (x:=i) (by simp)
        rwa [← Fintype.card_congr e,Fintype.card_fin] at h
      have d := a.delete v
      rw [← Prescription.offset_next] at d
      obtain ⟨n,q,D,g,h⟩ := ih k l (by omega) f d (by omega)
      exact ⟨n,q,D,g,(remove p (by omega) e a (by omega) i f v).trans h⟩
    exact ⟨r,p,_,Corners.rec_change ((recurrent_int A).mp (live (good_ints A) t)) e,Route.refl⟩

end Journey

end WilliamsSSE.Paper.Machine
end
