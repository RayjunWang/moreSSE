import Paper.TriangleShifts

/-! # First collection of the triangle word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

def finish (a b c f r : R) :=
  P (b*c*r)*(V (c*a)*(W (c*r)*(U (a*b)*(Y (b*r)*(X (a*f)*H 0 1 f r)))))

theorem split_first (a b c r : R) :
    X (a*r)*(W c*Y b) = V (c*(a*r))*(W c*(U (a*r*b)*(Y b*X (a*r)))) := by
  rw [extend_eq (xw ..),mul_assoc,mul_assoc,xy]

theorem frr (e : f*r=1) (x : R) : f*(x*r)=x := by
  rw [mul_left_comm,e,mul_one]

theorem right_rf (e : f*r=1) (x : R) : x*r*f=x := by rw [mul_right_comm,mul_assoc,e,mul_one]

theorem move_first (e : f*r=1) (a b c : R) :
    H 0 1 f r * (X (a*r)*(W c*Y b)) =
      V (c*a)*(W (c*r)*(U (a*b)*(Y (b*r)*(X (a*f)*H 0 1 f r)))) := by
  rw [split_first,exchange (shift01V e _),exchange (shift01W e _),
    exchange (shift01U e _),exchange (shift01Y e _),shift01X e,
    ← mul_assoc c a, right_rf e, ← mul_assoc f (a*r),frr e, mul_comm r b]

theorem first_path (e : (1-a*(b*c))*r=1) :
    X a * (Y b * W c) = ds a (b*c) r * finish a b c (1-a*(b*c)) r := by
  have h : X a * P (b*c) = ds a (b*c) r *
      (P (b*c*r) * H 0 1 (1-a*(b*c)) r * X (a*r)) := primary e
  rw [yw,extend_eq h]
  simp only [mul_assoc]
  rw [move_first e,finish,mul_assoc b c]

theorem factor (e : (1-a*(b*c))*r=1) :
    (1-a*b*c)*r=1 ∧ (1-c*a*b)*r=1 := by
  rw [mul_assoc,show c*a*b=a*(b*c) by ring]
  exact ⟨e,e⟩

end WilliamsSSE.Paper.TriangleSymbol
end
