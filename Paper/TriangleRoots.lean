import Paper.TriangleRelabel

/-! # The six roots of an oriented triangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

abbrev X (a : R) := root 0 1 (-a)
abbrev Y (b : R) := root 1 2 b
abbrev W (c : R) := root 2 0 c
abbrev U (u : R) := root 0 2 (-u)
abbrev P (p : R) := root 1 0 p
abbrev V (v : R) := root 2 1 v

theorem n01 : (0:ℕ) ≠ 1 := by decide
theorem n02 : (0:ℕ) ≠ 2 := by decide
theorem n12 : (1:ℕ) ≠ 2 := by decide

theorem xy (a b : R) : X a * Y b = U (a*b) * (Y b * X a) := by
  rw [X,Y,rchain n01 n12 n02,neg_mul]

theorem xw (a c : R) : X a * W c = V (c*a) * (W c * X a) := by
  simpa only [mul_neg,neg_neg] using! (family R).chain_rev n02.symm n01 n12.symm c (-a)

theorem yw (b c : R) : Y b * W c = P (b*c)*(W c*Y b) := rchain n12 n02.symm n01.symm b c

theorem up (u p : R) : U u * P p = Y (p*u) * (P p * U u) := by
  simpa only [mul_neg,neg_neg] using! (family R).chain_rev n01.symm n02 n12 p (-u)

theorem uv (u v : R) : U u * V v = X (u*v)*(V v*U u) := by
  rw [U,V,rchain n02 n12.symm n01,neg_mul]

theorem vw (v c : R) : Commute (V v) (W c) :=
  (family R).apart n12.symm n02.symm n02.symm n12 v c

theorem yp (b u : R) : Commute (Y b) (P u) :=
  (family R).apart n12 n01.symm n01.symm n12.symm b u

theorem yu (b u : R) : Commute (Y b) (U u) :=
  (family R).apart n12 n02 n12 n02.symm b (-u)

theorem xu (a u : R) : Commute (X a) (U u) :=
  (family R).apart n01 n02 n02 n01.symm (-a) (-u)

theorem xv (a v : R) : Commute (X a) (V v) :=
  (family R).apart n01 n12.symm n01 n12 (-a) v

theorem x_add (a b : R) : X a * X b = X (a+b) := by rw [X,X,X,neg_add,radd n01]
theorem y_add (a b : R) : Y a * Y b = Y (a+b) := (radd n12 ..).symm
theorem u_add (a b : R) : U a * U b = U (a+b) := by rw [U,U,U,neg_add,radd n02]
theorem p_add (a b : R) : P a * P b = P (a+b) := (radd n01.symm ..).symm

end WilliamsSSE.Paper.TriangleSymbol
end
