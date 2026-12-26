import Paper.RowPivots

/-! # Rational images and integral coordinates in the pivot rows -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {P : Rect m n} {Q : Rect n k}

def rational (P : Rect m n) := P.map (Int.castRingHom ℚ)
def lift (x : Fin m → ℤ) : Fin m → ℚ := (Int.castRingHom ℚ) ∘ x

theorem rational_mul (P : Rect m n) (Q : Rect n k) :
    rational (P*Q) = rational P * rational Q := Matrix.map_mul

theorem apply_lift (P : Rect m n) (x : Fin n → ℤ) :
    lift (P *ᵥ x) = rational P *ᵥ lift x :=
  funext (RingHom.map_mulVec (Int.castRingHom ℚ) P x)

theorem lift_inj : Function.Injective (@lift m) := by
  intro x y h
  exact funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

theorem OntoQ.surjective (p : OntoQ P) : Function.Surjective (rational P).mulVec := by
  obtain ⟨d,h,R,e⟩ := p
  have a : rational P * rational R = (d : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) := by
    rw [← rational_mul,e]
    ext i j
    simp only [rational,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases g : i = j <;> simp [Matrix.one_apply,g]
  have t : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt h)
  intro x
  refine ⟨rational R *ᵥ ((d : ℚ)⁻¹ • x),?_⟩
  rw [mulVec_mulVec,a,smul_mulVec,one_mulVec,smul_inv_smul₀ t]

theorem pivot_value {f : Fin n → Fin m}
    (h : ∀ i j, P (f i) j = if i=j then 1 else 0)
    (x : Fin n → ℚ) (i : Fin n) : (rational P *ᵥ x) (f i) = x i := by
  simp [rational,mulVec,dotProduct,h,apply_ite]

theorem Echelon.injective (e : Echelon P) :
    Function.Injective (rational P).mulVec := by
  obtain ⟨f,_,h,_⟩ := e
  intro x y eq
  funext i
  rw [← pivot_value h x i,eq,pivot_value h]

theorem Echelon.integral (e : Echelon P) {x : Fin m → ℤ} {y : Fin n → ℚ}
    (h : rational P *ᵥ y = lift x) : ∃ z, y = lift z := by
  obtain ⟨f,_,a,_⟩ := e
  refine ⟨x ∘ f,?_⟩
  funext i
  rw [← pivot_value a y i,h]
  rfl

end WilliamsSSE.Paper.RowTest
end
