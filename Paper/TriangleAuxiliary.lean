import Paper.TriangleSplit
import Paper.TriangleNegative

/-! # The spare coordinate and opposite-root formulas of Section 3 -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k : ℕ}

theorem auxiliary_index (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u v : Rˣ) :
    bracket (tor i k u) (tor j k v) = brace u v ∧
    tor i j v = tor j k v⁻¹ * (tor i k v⁻¹)⁻¹ ∧
    bracket (tor i k u) (tor i k v) = (brace u v)^2 := by
  refine ⟨common_last ij ik jk u v,?_,same_index ik u v⟩
  have w := spare ij ik jk v⁻¹
  rw [inv_inv] at w
  rw [← w,mul_inv_cancel_right]

theorem opposite (ij : i ≠ j) {a b r : R} (h : (1 + a*b)*r = 1) :
    root i j a * root j i b =
      root j i (b*r) * ds (-a) b r * H i j (1+a*b) r * root i j (a*r) := by
  have e : (1 - -a*b)*r = 1 := by rwa [neg_mul,sub_neg_eq_add]
  have p := any_pair ij e
  unfold Interchange at p
  simp only [neg_neg,neg_mul,sub_neg_eq_add,← mul_assoc] at p
  rw [p,(Symbols.central e _).eq]

/-- The diagonal error is twice as deep. The two root corrections lie
at triple depth. These bounds require no cancellation by t. -/
theorem corrections (t a b r : R) (d : ℕ) (ha : t^d ∣ a) (hb : t^d ∣ b)
    (h : (1+a*b)*r = 1) :
    t^(2*d) ∣ (1+a*b)-1 ∧ t^(2*d) ∣ r-1 ∧
    t^(3*d) ∣ a*r-a ∧ t^(3*d) ∣ b*r-b := by
  have hd : t^(2*d) ∣ a*b := by
    rw [two_mul, pow_add]
    exact mul_dvd_mul ha hb
  have e : r-1 = -(a*b*r) := by
    rw [add_mul,one_mul] at h
    rw [← h]
    abel
  have g : t^(2*d) ∣ r-1 := by
    rw [e]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hd _)
  have term (x : R) (hx : t^d ∣ x) : t^(3*d) ∣ x*r-x := by
    rw [show 3*d = d+2*d by omega,pow_add,← mul_sub_one]
    exact mul_dvd_mul hx g
  rw [add_sub_cancel_left]
  exact ⟨hd,g,term a ha,term b hb⟩

end WilliamsSSE.Paper.TriangleSymbol
end
