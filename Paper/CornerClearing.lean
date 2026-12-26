import Paper.CornerWhole

/-! # Clearing powers are exactly the powers for membership in the localized lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

theorem clock (v : Data Λ o f c) (u : z ∈ Λ) :
    Local.clock (Local.coeff o z) (model o c) = Local.coords c c (rep f z) := by
  rw [Local.clock,Local.value,Local.write v.order u (rep f),Local.coords,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,v.represents i]
  rfl

theorem delay (v : Data Λ o f c) (b : Basis (Fin n) ℚ (part e)) (p : Arrow e f x)
    (u : z ∈ Λ) (a : ∀ y, Commute z y) (k : ℕ) :
    Local.clock (Local.coeff o z) (model o c)^k * array b c p = array b c (p.delay a k) := by
  rw [clock v u,Local.coords_pow,← map_pow,Local.coords,array,array,← LinearMap.toMatrix_comp]
  apply congrArg (LinearMap.toMatrix b c)
  refine LinearMap.ext fun w => Subtype.ext ?_
  change z^k * (w.val*x) = w.val * (z^k*x)
  rw [← mul_assoc,((a w.val).pow_left _).eq,mul_assoc]

theorem clears (u : Data Λ o e b) (v : Data Λ o f c) (h : z ∈ Λ)
    (a : ∀ y, Commute z y) (p : Arrow e f x) :
    Local.Clears (Local.coeff o z) (model o c) (array b c p) ↔ Inside Λ z x := by
  apply exists_congr
  intro m
  rw [delay v b p h a m,integral u v]

end WilliamsSSE.Paper.Corner
end
