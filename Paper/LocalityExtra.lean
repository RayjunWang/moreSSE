import Paper.LocalityRows

/-! # Comparison of two extensions of the same normalizing matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}
variable {R S : Type} [CommRing R] [CommRing S] {T₁ T₂ : St S}
  {J : Matrix I I S} {Y : Matrix I I R} {y : St R}

theorem exterior (p : Preserves e T₁ J) (q : Preserves e T₂ J) :
    Preserves e (T₁*T₂⁻¹) 1 := by
  have cancel (v : Vec S) : project T₂ ((project T₂)⁻¹ v) = v :=
    (project T₂).apply_symm_apply v
  constructor
  · intro f
    rw [map_mul,map_inv,Equiv.Perm.mul_apply,p.rows,← q.rows,
      cancel,one_mulVec]
  intro x
  let g := (project T₂)⁻¹ (fill e x)
  have h : J *ᵥ (g ∘ e) = x := by
    rw [← q.rows]
    unfold g
    rw [cancel]
    exact funext (fill_named x e)
  have b : (project T₂)⁻¹ (fill e x) = fill e (g ∘ e) := by
    apply (project T₂).injective
    rw [cancel,q.columns,h]
  rw [map_mul,map_inv,Equiv.Perm.mul_apply,b,p.columns,h,one_mulVec]

/-- The spare block in the four rectangles accounts for the entire
difference between the displayed word and a word on paired slots. -/
theorem spare_commutes (φ : R →+* S) (onto : Function.Surjective φ)
    (h : Preserves e T₁ 1) (det : Y.det=1) (a : Displays e y Y) :
    Commute T₁ (push φ y) := by
  obtain ⟨r,L,o,p⟩ := find_pairing T₁ e
  let X := Y-1
  let B := Y.adjugate
  have l : B*Y=1 := by unfold B; rw [Matrix.adjugate_mul,det,one_smul]
  have u : Y*B=1 := by unfold B; rw [Matrix.mul_adjugate,det,one_smul]
  have w : 1+1*X = Y := by rw [Matrix.one_mul]; unfold X; abel
  let K := Slots.four e r L 1 X B
  have m := p.four_display 1 X B (by rw [w,l]) (by rw [w,u])
  rw [w] at m
  let v := y⁻¹ * K
  have k : Displays (Slots.join p.apart) v (fromBlocks 1 0 0 (1-X*B*1)) := by
    have t := (first_display p.apart (inv_display a l)).mul m
    simp only [fromBlocks_multiply,l,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
      Matrix.one_mul] at t
    exact t
  have c := p.commutes ((second_only p.apart k).changed φ onto)
  have d : Commute T₁ (push φ K) := by
    have z := p.transfer φ 1 X B B (by rw [map_one]; exact h)
      (by rw [Matrix.mul_one, Matrix.one_mul])
    rw [Matrix.mul_one] at z
    exact z
  rw [show y = K*v⁻¹ by unfold v; group,map_mul,map_inv]
  exact d.mul_right c.symm.inv_right

end WilliamsSSE.Paper.Locality
end
