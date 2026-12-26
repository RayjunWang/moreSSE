import Paper.TriangleBalance

/-! # Opposite-root interchange with the correction from both tori -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

def pair (i j k : ℕ) (a d u : Rˣ) := tor i k (a*u) * tor j k d

def reversePair (i j k : ℕ) (a d u : Rˣ) := tor j k (u*d)*tor i k a

theorem center (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a d u : Rˣ) (x y : R) (e : 1-x*((d:R)*y)=↑u⁻¹) (z : St R)
    (w : root i j (-(x*u))*pair i j k a d u=pair i j k a d u*z) :
    root i j (-x)*(root j i (d*y)*pair i j k a d u) =
      ds (x*d) y (u:R)*(brace a (u*d)*
        (root j i (d*y*u)*(reversePair i j k a d u*z))) := by
  have g : (1-x*((d:R)*y))*(u:R)=1 := by rw [e,mul_comm,vr]
  have t := any_pair ij g
  unfold Interchange at t
  rw [e,split_price u d x y e] at t
  have b : H i j (↑u⁻¹) (u:R)=tor i j u⁻¹ := by rw [tor,inv_inv]
  rw [b] at t
  rw [extend_eq t]
  simp only [assoc]
  rw [exchange (central u d _).inv_left.eq,w,← assoc (tor i j _)]
  unfold pair reversePair
  rw [balance ij ik jk,assoc (brace u d),inv_mul_cancel_left]
  simp only [assoc]
  rw [exchange (central a (u*d) _).symm.eq]

theorem movement (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a d u : Rˣ) (b c : R) :
    pair i j k a d u*root j i c=
      root j i (d*c*↑(a*u)⁻¹)*pair i j k a d u ∧
    pair i j k a d u*root i j b =
      root i j (↑(a*u)*(b*↑d⁻¹))*pair i j k a d u := by
  constructor
  · rw [pair,assoc,shift_left d ij.symm jk ik,exchange (shift_right _ ij ik jk _)]
  rw [pair,assoc,shift_right d ij.symm jk ik,exchange (shift_left _ ij ik jk _)]

end WilliamsSSE.Paper.TriangleSymbol
end
