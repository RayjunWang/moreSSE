import Paper.LocalityCompanion

/-! # Shears of depth greater than N in constant integral bases -/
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

/-- An elementary shear in an integral basis. Keeping the basis
constant allows us to transport the charge at both ends together. -/
inductive Deep (N : ℕ) : Matrix I I Z → Prop
  | one : Deep N 1
  | shear (C D : Block I) (l : C*D=1) (r : D*C=1) (p : StableWord (cm C))
      (i j : I) (t : i≠j) (z : ℤ) (d : ℕ) (h : N < d) :
      Deep N (cm D * factor d (Matrix.single i j z) * cm C)
  | mul {U V : Matrix I I Z} : Deep N U → Deep N V → Deep N (U*V)

theorem const_mul (h : C*D=1) : cm C * cm D = 1 := by rw [← cm_mul,h,show cm (1:Block I)=1 from Matrix.map_one _ (map_zero _) (map_one _)]

theorem factor_eq (r : D*C=1) (d : ℕ) (E : Block I) :
    cm D * factor d E * cm C = factor d (D*E*C) := by
  rw [Delay.factor,Delay.factor,high,high,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    const_mul r,Matrix.mul_smul,Matrix.smul_mul,cm_mul,cm_mul]

theorem Deep.inv (p : Deep N U) :
    ∃ V : Matrix I I Z, U*V=1 ∧ V*U=1 := by
  induction p with
  | one => exact ⟨1,Matrix.one_mul _,Matrix.one_mul _⟩
  | shear C D l r _ i j t z d _ =>
    have q := (Steps.mono i j t z d (show 0 < d by omega)).inv
    obtain ⟨V,p,g⟩ := q
    have cancel (U V : Matrix I I Z) (a : U*V=1) :
        cm D*U*cm C*(cm D*V*cm C) = 1 := by
      calc
        _ = cm D*(U*(cm C*cm D)*V)*cm C := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [const_mul l,Matrix.mul_one,a,Matrix.mul_one,const_mul r]
    exact ⟨_,cancel _ _ p,cancel _ _ g⟩
  | mul _ _ ia ib =>
    obtain ⟨U,p,q⟩ := ia
    obtain ⟨V,r,s⟩ := ib
    exact ⟨V*U,by rw [Matrix.mul_assoc,← Matrix.mul_assoc _ V,r,Matrix.one_mul,p],
      by rw [Matrix.mul_assoc,← Matrix.mul_assoc U,q,Matrix.one_mul,s]⟩

theorem Deep.model (p : Deep N U) (m : Model P (Marks.cols a U)) : Model (U*P) a := by
  obtain ⟨V,h,y⟩ := p.inv
  have t := m.row y h
  rwa [← Bridge.cols_mul,h,Bridge.cols_id] at t

theorem Deep.initial (p : Deep N U) : layer U 0 = 1 := by
  induction p with
  | one => rw [layer_one,if_pos rfl]
  | shear C D _ r _ i j t z d _ =>
    rw [factor_eq r,Delay.factor,layer_add,layer_one,high_coeff,if_neg (show (0:ℕ)≠d by omega),
      add_zero,if_pos rfl]
  | mul _ _ h g => exact aug_mul h g

end WilliamsSSE.Paper.Locality
end
