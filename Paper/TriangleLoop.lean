import Paper.TriangleSplit

/-! # Splitting one loop off a scalar factor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

theorem single_out (ij : i ≠ j) (a b : Rˣ) (V : R)
    (e : ↑(a*b)+V=(a:R)) :
    root i j (-1) * root j i (-V*↑(a*b)⁻¹) =
      root j i (-V*↑a⁻¹) * tor i j b⁻¹ * root i j (- (b:R)) := by
  have x : 1- -V * ↑(a*b)⁻¹=↑b⁻¹ := by
    calc
      _ = (↑(a*b) + V)*↑(a*b)⁻¹ := by rw [add_mul,vr,neg_mul,sub_neg_eq_add]
      _ = _ := by
        rw [e,mul_inv_rev,Units.val_mul,mul_left_comm,vr,mul_one]
  have t := one_swap ij (show (1- -V*↑(a*b)⁻¹)*(b:R)=1 by rw [x,mul_comm,vr])
  have w : -V*↑(a*b)⁻¹*(b:R) = -V*↑a⁻¹ := by
    rw [mul_inv_rev,Units.val_mul,mul_assoc,mul_right_comm (↑b⁻¹:R),
      mul_comm (↑b⁻¹:R),vr,one_mul]
  rw [x,w] at t
  rw [tor,inv_inv]
  exact t

theorem loop (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a b : Rˣ) (U V : R) (e : (a:R)=1-U) (w : ↑(a*b)+V=(a:R)) :
    root i j (-1)*tor i k (a*b)*root j i (-V)*root i j 1 =
      root j i (-V*↑a⁻¹)*tor i k a*tor j k b*root i j (-U*↑a⁻¹) := by
  have t : -(b:R)+↑(a*b)=↑(a*b)*(-U*↑a⁻¹) := by
    calc
      _ = (b:R) * (-U) := by rw [Units.val_mul,e];ring
      _ = (b:R) * (-U) * ((a:R)*↑a⁻¹) := by rw [vr,mul_one]
      _ = _ := by rw [Units.val_mul];ring
  rw [assoc (root j i _) (tor i k a),← split ij ik jk]
  simp only [assoc]
  rw [exchange (shift_right _ ij ik jk _),shift_left _ ij ik jk,mul_one,
    extend_eq (single_out ij a b V w)]
  simp only [assoc]
  rw [← assoc (root i j _),← radd ij,t,shift_left _ ij ik jk]

end WilliamsSSE.Paper.TriangleSymbol
end
