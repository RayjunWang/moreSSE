import Paper.StablePivot

/-! # A simultaneous section of finitely many lattice equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Elimination
open WilliamsSSE.Lattice Module Matrix
open WilliamsSSE.Linear (Height)
variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] {L : AddSubgroup V}
  {a : Gauge V} {F : I → Dual ℚ V} {n h m u d k j r H t w : ℕ}
  {b : Basis (Fin n) ℚ V} {X : Matrix I (Fin n) ℤ} {Y : Matrix (Fin n) I ℤ}
  {W : Submodule ℚ V}

def sectionMap (F : I → Dual ℚ V) (b : Basis (Fin n) ℚ V)
    (Y : Matrix (Fin n) I ℤ) : V →ₗ[ℚ] V :=
  ∑ j, ∑ i, ((Y j i:ℚ) • F i).smulRight (b j)

theorem apply_section (v : V) :
    sectionMap F b Y v=∑ j, ∑ i, ((Y j i:ℚ)*F i v) • b j := by
  simp only [sectionMap,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem section_on_base (p : X*Y*X=d • X) (g : ∀ i j, F i (b j)=(X i j:ℚ))
    (i : I) (j : Fin n) : F i (sectionMap F b Y (b j))=d • F i (b j) := by
  have e := congrArg (fun M : Matrix I (Fin n) ℤ => (M i j:ℚ)) p
  simp only [Matrix.mul_apply,Finset.sum_mul,Int.cast_sum,Int.cast_mul,Matrix.smul_apply,
    nsmul_eq_mul,Int.cast_natCast] at e
  rw [apply_section]
  simp only [map_sum,map_smul,smul_eq_mul,g,nsmul_eq_mul]
  rw [← e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intros
  ring

theorem section_eq (p : X*Y*X=d • X) (g : ∀ i j, F i (b j)=(X i j:ℚ))
    (v : V) (i : I) : F i (sectionMap F b Y v)=d • F i v := by
  have e : (F i).comp (sectionMap F b Y) = d • F i :=
    b.ext fun j => section_on_base p g i j
  exact LinearMap.congr_fun e v

theorem section_zero (v : V) (p : ∀ i, F i v=0) : sectionMap F b Y v=0 := by
  simp [apply_section,p]

end WilliamsSSE.Paper.Elimination
end
