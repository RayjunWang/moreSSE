import Paper.TriangleSecond

/-! # Matching the final factors in the two collections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

theorem two_diagonal (e : f*r=1) (a : R) :
    H 2 1 f r*(X (a*f)*H 0 2 f r) = X (a*f*f)*H 0 1 f r := by
  rw [exchange (shift21X e _),join n01 n02.symm n12.symm e]

theorem final_pair (e : (1-c*a*b)*r=1) :
    Y b*(V (c*a*r)*(X (a*(1-c*a*b))*H 0 2 (1-c*a*b) r)) =
      ds (c*a) b r * (V (c*a)*(Y (b*r)*(X (a*(1-c*a*b)*(1-c*a*b))*H 0 1 (1-c*a*b) r))) := by
  rw [extend_eq (pair_21 e)]
  simp only [assoc]
  rw [two_diagonal e]

theorem carry (u v y z : R) (w : St R) :
    U u * (V v * (Y y * (X z * w))) =
      V v * (U (u+u*v*y)*(Y y*(X (u*v+z)*w))) := by
  rw [extend_eq (uv _ _)]
  simp only [assoc]
  rw [exchange (xv _ _).eq,exchange (xu _ _).eq,extend_eq (xy _ _)]
  simp only [assoc]
  rw [← assoc (X _) (X _),x_add,← assoc (U _) (U _),u_add]

theorem match_tail (e : f*r=1) (h : f=1-c*a*b) :
    U (a*b*f)*(V (c*a)*(Y (b*r)*(X (a*f*f)*H 0 1 f r))) =
      V (c*a)*(U (a*b)*(Y (b*r)*(X (a*f)*H 0 1 f r))) := by
  have d : a*b*f+a*b*f*(c*a)*(b*r)=a*b := by
    calc
      _ = a*b*f+(a*b*(c*a*b))*(f*r) := by ring
      _ = a*b := by rw [e,h];ring
  have u : a*b*f*(c*a)+a*f*f=a*f := by rw [h];ring
  rw [carry,d,u]

theorem third_path (e : (1-c*a*b)*r=1) :
    middle a b c (1-c*a*b) r = ds (c*a) b r * finish a b c (1-c*a*b) r := by
  rw [middle,final_pair e,exchange (Symbols.central e (U _)).symm.eq,
    exchange (Symbols.central e (W _)).symm.eq,exchange (Symbols.central e (P _)).symm.eq,
    match_tail e rfl,exchange (vw _ _).symm.eq,finish]

theorem product (e : (1-a*(b*c))*r=1) :
    ds a (b*c) r = ds (a*b) c r * ds (c*a) b r := by
  obtain ⟨x,y⟩ := factor e
  apply mul_right_cancel (b:=finish a b c (1-a*(b*c)) r)
  rw [← first_path e,second_path x,show a*b*c=c*a*b by ring,third_path y,
    show c*a*b=a*(b*c) by ring,assoc]

end WilliamsSSE.Paper.TriangleSymbol
end
