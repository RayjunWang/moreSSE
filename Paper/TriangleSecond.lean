import Paper.TriangleFirst

/-! # Exposing the second opposite pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

theorem assoc (x y z : St R) : x*y*z=x*(y*z) := mul_assoc ..

theorem rearrange (a b c : R) :
    X a * (Y b * W c) =
      P (b*c)*(Y (b*(a*b*c))*(U (a*b)*(W c*(Y b*(V (c*a)*X a))))) := by
  rw [extend_eq (xy a b),assoc,assoc,xw,exchange (vw _ _).eq,
    extend_eq (yw b c),assoc,assoc,extend_eq (up ..),assoc,assoc,
    exchange (yp _ _).eq,show b*c*(a*b)=b*(a*b*c) by ring]

theorem circle (e : (1-s)*r=1) (b c : R) (z : St R) :
    P (b*c) * (Y (b*s) * (W (c*r) * z)) = P (b*c*r)*(W (c*r)*(Y (b*s)*z)) := by
  have t : b*c+b*s*(c*r)=b*c*r := by linear_combination -(b*c)*e
  rw [extend_eq (yw _ _),assoc,assoc,← assoc (P _) (P _),p_add,t]

theorem move_second (e : f*r=1) (a b c : R) :
    H 0 2 f r * (U (a*b*r)*(Y b*(V (c*a)*X a))) =
      U (a*b*f)*(Y (b*f)*(V (c*a*r)*(X (a*f)*H 0 2 f r))) := by
  rw [exchange (shift02U e _),exchange (shift02Y e _),exchange (shift02V e _),
    shift02X e,frr e,mul_comm f a,mul_comm r (c*a)]

theorem simplify_y (a b c : R) (z : St R) :
    Y (b*(a*b*c))*(U (a*b*(1-a*b*c))*(Y (b*(1-a*b*c))*z)) =
      U (a*b*(1-a*b*c))*(Y b*z) := by
  rw [exchange (yu _ _).eq,← assoc (Y _) (Y _),y_add,show b*(a*b*c)+b*(1-a*b*c)=b by ring]

def middle (a b c f r : R) :=
  P (b*c*r)*(W (c*r)*(U (a*b*f)*(Y b*(V (c*a*r)*(X (a*f)*H 0 2 f r)))))

theorem second_path (e : (1-a*b*c)*r=1) :
    X a * (Y b * W c) = ds (a*b) c r * middle a b c (1-a*b*c) r := by
  have h : U (a*b) * W c = ds (a*b) c r *
      (W (c*r) * H 0 2 (1-a*b*c) r * U (a*b*r)) := second e
  rw [rearrange,extend_eq h]
  simp only [assoc]
  rw [exchange (Symbols.central e (Y _)).symm.eq,exchange (Symbols.central e (P _)).symm.eq,
    circle e,move_second e,simplify_y,middle]

end WilliamsSSE.Paper.TriangleSymbol
end
