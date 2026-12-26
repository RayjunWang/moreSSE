import Paper.TriangleExchange

/-! # An adjacent pivot interchange, over an arbitrary commutative ring -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

def before (i j k : ℕ) (a d u : Rˣ) (b c : R) :=
  root j i (c*↑a⁻¹) * (reversePair i j k a d u * root i j (b*↑a⁻¹))

def after (i j k : ℕ) (a d u : Rˣ) (b c : R) :=
  root i j (b*↑d⁻¹) * (pair i j k a d u * root j i (c*↑d⁻¹))

theorem pivot_condition (a d u : Rˣ) (b c : R)
    (e : (a:R)*d-b*c=↑(a*u*d)) :
    1-(-(b*↑d⁻¹))*((d:R)*(c*↑(a*u*d)⁻¹))=↑u⁻¹ := by
  have h : (a:R)*d*↑(a*u*d)⁻¹ = (↑u⁻¹:R) := by
    rw [mul_inv_rev,mul_inv_rev,Units.val_mul,Units.val_mul]
    calc
      _ = (a:R)*↑a⁻¹*((d:R)*↑d⁻¹)*↑u⁻¹ := by ring
      _ = _ := by rw [vr,vr,one_mul,one_mul]
  have g : (b*c)*↑(a*u*d)⁻¹=↑u⁻¹-1 := by
    rw [show b*c=(a:R)*d-↑(a*u*d) by rw [← e,sub_sub_cancel],sub_mul,h,vr]
  calc
    _ = 1+(b*c)*↑(a*u*d)⁻¹*((d:R)*↑d⁻¹) := by ring
    _ = _ := by rw [vr,mul_one,g];ring

theorem lower_price (a d u : Rˣ) (c : R) :
    (d:R)*(c*↑(a*u*d)⁻¹) = c*↑(a*u)⁻¹ := by
  rw [mul_inv_rev,Units.val_mul]
  calc
    _ = c*↑(a*u)⁻¹*((d:R)*↑d⁻¹) := by ring
    _ = _ := by rw [vr,mul_one]

theorem pivot (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a d u : Rˣ) (b c : R) (e : (a:R)*d-b*c=↑(a*u*d)) :
    after i j k a d u b c =
      ds (-b) (c*↑(a*u*d)⁻¹) (u:R)*(brace a (u*d)*before i j k a d u b c) := by
  obtain ⟨l,g⟩ := movement ij ik jk a d u (b*↑a⁻¹) (c*↑d⁻¹)
  have z : -(b*↑d⁻¹)*d= -b := by rw [neg_mul,mul_assoc,mul_comm (↑d⁻¹:R),vr,mul_one]
  have t : ↑(a*u)*(b*↑a⁻¹*↑d⁻¹)= -(-(b*↑d⁻¹)*u) := by
    rw [Units.val_mul]
    calc
      _ = (a:R)*↑a⁻¹*(b*↑d⁻¹*u) := by ring
      _ = _ := by rw [vr,one_mul,neg_mul,neg_neg]
  rw [t] at g
  have w := center ij ik jk a d u _ _ (pivot_condition a d u b c e) _ g.symm
  have y : c*↑(a*u)⁻¹*u=c*↑a⁻¹ := by
    rw [mul_inv_rev,Units.val_mul]
    calc
      _ = c*↑a⁻¹*((u:R)*↑u⁻¹) := by ring
      _ = _ := by rw [vr,mul_one]
  rw [lower_price,z,neg_neg,y] at w
  rw [show (d:R)*(c*↑d⁻¹)=c from frr (vr d) c] at l
  rw [after,l,w]
  rfl

end WilliamsSSE.Paper.TriangleSymbol
end
