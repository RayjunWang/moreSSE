import Paper.PerronPencil

/-! # Integer determinant comparisons, including equality at a dyadic endpoint -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}

theorem cramer_rule (p : Normal A r w x i) (t h : ℕ) :
    (pencil A t h).det ≠ 0 ∧ (∀ j,
      0 ≤ (pencil A t h).det * ((pencil A t h).updateCol j (fun _ => 1)).det) ↔ h*r < t := by
  by_cases hn : (pencil A t h).det = 0
  · simp only [hn,ne_eq,not_true_eq_false,false_and,false_iff]
    exact fun g => (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (invertible p g))) hn
  have z : IsUnit (pencil A t h) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨y,q⟩ := (mulVec_surjective_iff_isUnit.mpr z) (fun _ => 1)
  have d (j : I) : 0 ≤ (pencil A t h).det * ((pencil A t h).updateCol j (fun _ => 1)).det ↔
      0 ≤ y j := by
    rw [← Matrix.cramer_apply,← q,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
      smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul,← mul_assoc,← sq]
    exact mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hn)
  simp only [d,and_iff_right hn]
  exact ⟨fun c => compare_of_solution p q c, fun e => reflect_order p e (by
    rw [q]
    exact fun _ => zero_le_one)⟩

def integerPencil (A : Matrix I I ℕ) (t h : ℕ) : Matrix I I ℤ :=
  (t:ℤ) • (1 : Matrix I I ℤ) - (h:ℤ) • Williams.PositiveDelay.ints A

def above (A : Matrix I I ℕ) (t h : ℕ) : Bool :=
  let P := integerPencil A t h
  decide (P.det ≠ 0 ∧ ∀ j, 0 ≤ P.det * (P.updateCol j (fun _ => 1)).det)

omit [Fintype I] in
theorem cast_pencil (A : Matrix I I ℕ) (t h : ℕ) :
    (integerPencil A t h).map (Int.castRingHom ℝ) = pencil A t h := by
  ext j k
  simp only [integerPencil,pencil,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,Williams.PositiveDelay.ints,realM,Int.coe_castRingHom,
    Nat.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  split <;> simp

theorem cast_det (P : Matrix I I ℤ) :
    (P.det : ℝ) = (P.map (Int.castRingHom ℝ)).det := (Int.castRingHom ℝ).map_det P

theorem above_iff (p : Normal A r w x i) (t h : ℕ) :
    above A t h = true ↔ h*r < t := by
  rw [above,decide_eq_true_eq,← cramer_rule p,← cast_pencil]
  have m (j : I) : ((integerPencil A t h).map (Int.castRingHom ℝ)).updateCol j
      (fun _ => 1) = ((integerPencil A t h).updateCol j (fun _ => 1)).map (Int.castRingHom ℝ) := by
    rw [Matrix.map_updateCol]
    simp [Function.comp_def]
  simp only [m,← cast_det,← Int.cast_mul,ne_eq,Int.cast_eq_zero]
  norm_cast

end WilliamsSSE.Paper.PerronTest
end
