import Paper.SmallInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-! # Keeping an isomorphism while moving coefficients to a finite grid -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix Polynomial
variable {I : Type} {m n r t : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

def test (A B : Mat n) := ((X : ℚ[X]) • A.map C + B.map C).det

theorem specialize (A B : Mat n) (x : ℚ) :
    (test A B).eval x = (x • A+B).det := by
  rw [test,← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  change eval x ((X : ℚ[X]) * C (A i j) + C (B i j)) = x * A i j+B i j
  simp
  exact mul_comm ..

theorem line (A B : Mat n) (a : ℚ) (h : (a • A+B).det ≠ 0) :
    ∃ i : Fin (n+1), ((i.val:ℚ) • A+B).det ≠ 0 := by
  have e : test A B ≠ 0 := by
    intro z
    rw [← specialize,z,eval_zero] at h
    contradiction
  by_contra! v
  let f (i : Fin (n+1)) : ℚ := i.val
  have p : Function.Injective f := by
    intro i j w
    exact Fin.ext (by exact_mod_cast (show (i.val:ℚ) = j.val from w))
  have c := card_le_degree_of_subset_roots (p:=test A B) (Z:=Finset.univ.image f)
    (by
      intro x u
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ Finset.univ.image f from u)
      exact (mem_roots e).mpr (by rw [IsRoot,specialize];exact v i))
  have q := c.trans (natDegree_det_X_add_C_le A B)
  rw [Finset.card_image_of_injective _ p,Finset.card_univ,Fintype.card_fin,Fintype.card_fin] at q
  omega

theorem grid_aux (F : (I → ℚ) →ₗ[ℚ] Mat n) (s : Finset I)
    (x : I → ℚ) (h : (F x).det ≠ 0) :
    ∃ y, (F y).det ≠ 0 ∧ (∀ i ∈ s, ∃ k : Fin (n+1), y i = k.val) ∧
      ∀ i ∉ s, y i = x i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,h,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,v,p,q⟩ := ih
    let e : I → ℚ := fun j => if j=i then 1 else 0
    let u := y-y i • e
    have l (a : ℚ) : F (a • e + u) = a • F e + F u := by rw [map_add,map_smul]
    have t : (y i • F e + F u).det ≠ 0 := by
      rw [← l,show y i • e+u=y by unfold u;abel]
      exact v
    obtain ⟨k,w⟩ := line _ _ _ t
    refine ⟨(k.val:ℚ) • e+u,by rw [l];exact w,?_,?_⟩
    · intro j z
      rcases Finset.mem_insert.mp z with rfl|m
      · exact ⟨k,by simp [u,e]⟩
      have r : j≠i := by rintro rfl; exact hi m
      simpa [u,e,r] using p j m
    · intro j z
      simp only [Finset.mem_insert,not_or] at z
      simp [u,e,z.1,q j z.2]

theorem grid [Fintype I] (F : (I → ℚ) →ₗ[ℚ] Mat n) (x : I → ℚ) (h : (F x).det ≠ 0) :
    ∃ z : I → Fin (n+1), (F fun i => ((z i).val:ℚ)).det ≠ 0 := by
  obtain ⟨y,w,u,_⟩ := grid_aux F Finset.univ x h
  choose z t using fun i => u i (Finset.mem_univ _)
  exact ⟨z,by rwa [← funext t]⟩

end WilliamsSSE.Paper.Frames
end
