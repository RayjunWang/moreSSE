import Paper.OrbitSchur

/-! # A finite determinant test for positive definiteness -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}
open Filter Topology
variable {T U X Y : Sq k}
open scoped ComplexOrder

theorem enlarge {X : Sq (k+1)} (h : X.IsHermitian)
    (p : (X.submatrix Fin.castSucc Fin.castSucc).PosDef) (q : 0 < X.det) : X.PosDef := by
  let u := fun _ : Fin 1 => Fin.last k
  let A := X.submatrix Fin.castSucc Fin.castSucc
  let B := X.submatrix Fin.castSucc u
  let D := X.submatrix u u
  let e : (Fin k ⊕ Fin 1) ≃ Fin (k+1) := finSumFinEquiv
  have z : X.submatrix e e = fromBlocks A B Bᴴ D := by
    have left (i : Fin k) : e (Sum.inl i) = i.castSucc := rfl
    have right (i : Fin 1) : e (Sum.inr i) = u i := by rw [Subsingleton.elim i 0]; rfl
    apply Matrix.ext
    rintro (i|i) (j|j)
    · rw [submatrix_apply,left,left];rfl
    · rw [submatrix_apply,left,right];rfl
    · rw [submatrix_apply,right,left]
      exact (h.apply _ _).symm
    · rw [submatrix_apply,right,right];rfl
  rw [← det_submatrix_equiv_self e,z] at q
  have w := border_positive p q
  rw [← z] at w
  simpa using w.submatrix e.symm.injective

def Principal (X : Sq k) := ∀ n (h : n ≤ k), 0 < (X.submatrix (Fin.castLE h) (Fin.castLE h)).det

theorem Principal.positive (h : X.IsHermitian) (s : Principal X) : X.PosDef := by
  induction k with
  | zero =>
    have z : X = 1 := Subsingleton.elim _ _
    rw [z]
    exact PosDef.one
  | succ k ih =>
    apply enlarge h
    · apply ih (h.submatrix Fin.castSucc)
      intro n t
      exact s n (by omega)
    exact s (k+1) le_rfl

theorem principal : X.PosDef ↔ X.IsHermitian ∧ Principal X := by
  constructor
  · intro s
    exact ⟨s.1,fun _ h => (s.submatrix (Fin.castLE_injective h)).det_pos⟩
  exact fun h => h.2.positive h.1

end WilliamsSSE.Paper.Orbit
end
