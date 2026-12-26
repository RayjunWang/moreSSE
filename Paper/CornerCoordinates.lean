import Paper.CornerEvaluate

/-! # Matrix intertwining with the entire order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

theorem law (u : Data Λ o e b) (v : Data Λ o f c) (p : Arrow e f x)
    (i : Option (Fin s)) :
    Forms.rational n (model o c i) * array b c p =
      array b c p * Forms.rational n (model o b i) := by
  rw [v.represents i,u.represents i,Local.coords,Local.coords,array,
    ← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
  congr 1
  have l (a : E) : linear (act p) a :=
    LinearMap.ext fun v => Subtype.ext (mul_assoc a v.val x).symm
  cases i with
  | none => exact l 1
  | some i => exact l (o i)

theorem recover (u : Data Λ o e b) (v : Data Λ o f c)
    (h : ∀ i, Forms.rational n (model o c i) * P = P * Forms.rational n (model o b i)) :
    ∃ x, ∃ p : Arrow e f x, array b c p = P := by
  let φ := Matrix.toLin b c P
  have a : LinearMap.toMatrix b c φ = P := LinearMap.toMatrix_toLin ..
  have l (i : Fin s) : linear φ (o i) := by
    have q := h (some i)
    rw [v.represents,u.represents,Local.coords,Local.coords,← a,← LinearMap.toMatrix_comp,
      ← LinearMap.toMatrix_comp] at q
    exact (LinearMap.toMatrix b c).injective q
  obtain ⟨x,p,t⟩ := evaluate φ u.fixed (extend φ l)
  exact ⟨x,p,by rw [array,t,a]⟩

theorem identify (b : Basis (Fin n) ℚ (part e)) (a : e*e=e)
    (p : Arrow e e x) : array b b p = 1 ↔ x=e := by
  rw [← unit b a]
  exact ⟨fun h => unique a ((LinearMap.toMatrix b b).injective h),by rintro rfl; rfl⟩

end WilliamsSSE.Paper.Corner
end
