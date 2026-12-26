import Paper.LyapUnique

/-! # Leading principal minors of the cleared solution -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [Fintype J] {x : I → ℂ}
  {h D k n m e f a b d : ℕ} {z w : ℂ} {u v : ℤ}
variable {R : Type} [CommRing R] {δ : ℂ} {T U X Y : Sq k}
open scoped ComplexOrder

theorem principal_scale (p : 0 < z) : Principal (z • X) ↔ Principal X := by
  have t (n : ℕ) (f : n ≤ k) :
      0 < ((z • X).submatrix (Fin.castLE f) (Fin.castLE f)).det ↔
      0 < (X.submatrix (Fin.castLE f) (Fin.castLE f)).det := by
    change 0 < (z • (X.submatrix (Fin.castLE f) (Fin.castLE f))).det ↔ _
    rw [Matrix.det_smul]
    have v := pow_pos p (Fintype.card (Fin n))
    exact ⟨positive_right v,mul_pos v⟩
  simp only [Principal,t]

theorem positive_square (q : z.im = 0) (t : z ≠ 0) : 0 < z^2 := by
  have v : z.re ≠ 0 := by
    intro h
    exact t (Complex.ext h q)
  rw [Complex.pos_iff,sq,Complex.mul_re,Complex.mul_im,q]
  simp [← sq,sq_pos_of_ne_zero v]

theorem cleared (a : δ ≠ 0) (f : U = δ • T) (c : Tᵀ = Tᴴ)
    (v : (linear δ U).det.im = 0) :
    (linear δ U).det ≠ 0 ∧ Principal (solution δ U) ↔ Test T := by
  constructor
  · rintro ⟨d,p⟩
    have g := (unique_sol a f c).mpr d
    obtain ⟨X,q,_⟩ := g
    rw [formula a f c q,principal_scale (positive_square v d)] at p
    exact ⟨(unique_sol a f c).mpr d,X,q,p.positive (unique_hermitian ((unique_sol a f c).mpr d) q)⟩
  rintro ⟨g,X,q,p⟩
  have d := (unique_sol a f c).mp g
  rw [formula a f c q,principal_scale (positive_square v d)]
  exact ⟨d,(principal.mp p).2⟩

end WilliamsSSE.Paper.PerronTest
end
