import Paper.TriangleRoots

/-! # Diagonal movements on the triangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

theorem shift01V (e : f*r=1) (x : R) :
    H 0 1 f r * V x = V (x*f) * H 0 1 f r := by
  simpa [weight,V] using torus_shift n01 n12.symm e x

theorem shift01W (e : f*r=1) (x : R) :
    H 0 1 f r * W x = W (x*r) * H 0 1 f r := by
  simpa [weight,W] using torus_shift n01 n02.symm e x

theorem shift01U (e : f*r=1) (x : R) :
    H 0 1 f r * U x = U (f*x) * H 0 1 f r := by
  simpa [weight,U] using torus_shift n01 n02 e (-x)

theorem shift01Y (e : f*r=1) (x : R) :
    H 0 1 f r * Y x = Y (r*x) * H 0 1 f r := by
  simpa [weight,Y] using torus_shift n01 n12 e x

theorem shift01X (e : f*r=1) (x : R) :
    H 0 1 f r * X x = X (f*x*f) * H 0 1 f r := by
  simpa [weight,X] using torus_shift n01 n01 e (-x)

theorem shift02U (e : f*r=1) (x : R) :
    H 0 2 f r * U x = U (f*x*f) * H 0 2 f r := by
  simpa [weight,U] using torus_shift n02 n02 e (-x)

theorem shift02Y (e : f*r=1) (x : R) :
    H 0 2 f r * Y x = Y (x*f) * H 0 2 f r := by
  simpa [weight,Y] using torus_shift n02 n12 e x

theorem shift02V (e : f*r=1) (x : R) :
    H 0 2 f r * V x = V (r*x) * H 0 2 f r := by
  simpa [weight,V] using torus_shift n02 n12.symm e x

theorem shift02X (e : f*r=1) (x : R) :
    H 0 2 f r * X x = X (f*x) * H 0 2 f r := by
  simpa [weight,X] using torus_shift n02 n01 e (-x)

theorem shift21X (e : f*r=1) (x : R) :
    H 2 1 f r * X x = X (x*f) * H 2 1 f r := by
  simpa [weight,X] using torus_shift n12.symm n01 e (-x)


theorem pair_21 (e : (1-a*b)*r=1) :
    Y b * V (a*r) = ds a b r * (V a * Y (b*r) * H 2 1 (1-a*b) r) := by
  have h := third e
  unfold Interchange at h
  rw [rneg n12.symm a,rneg n12.symm (a*r),inv_mul_eq_iff_eq_mul,
    ← mul_assoc (ds _ _ _),← mul_assoc (root 2 1 a),eq_mul_inv_iff_mul_eq] at h
  rw [h,← mul_assoc,← (Symbols.central e _).eq]
  simp only [Y,V,mul_assoc]

end WilliamsSSE.Paper.TriangleSymbol
end
