import Paper.ResidueSymbol

/-! # The symbol laws in cyclic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem Permitted.mul (g : Permitted h x y) (z : RingAt N) : Permitted h (z*x) y := by
  rw [Permitted,mul_assoc,map_mul,show aug h (x*y)=0 from g,mul_zero]

theorem Permitted.diff (g : Permitted h x y) (q : Permitted h z y) : Permitted h (z-x) y := by
  rw [Permitted,sub_mul,map_sub,show aug h (x*y)=0 from g,show aug h (z*y)=0 from q,sub_self]

theorem Permitted.addition (g : Permitted h x y) (q : Permitted h z y) :
    Permitted h (plus y x z) y := by
  have a : aug h (x*y)=0 := g
  have b : aug h (z*y)=0 := q
  rw [Permitted,plus,add_mul,mul_right_comm z,map_add,a,map_mul,b,zero_mul,zero_add]

theorem digit_zero (h : 0 < N) (y : RingAt N) : digit h 0 y=0 := by
  have q : Permitted h 0 y := by simp [Permitted]
  apply ext (h:=h)
  rw [read q (u:=1) (by simp),Factorial.zero_left,neg_zero,encode_zero]
  rfl

theorem digit_skew (g : Permitted h x y) : digit h x y = -digit h y x := by
  apply ext (h:=h)
  rw [read g g.unit,Symbols.skew g.unit,← read g.symm (by rw [mul_comm y];exact g.unit),
    encode_neg h (-digit h y x),Subgroup.coe_inv]

theorem digit_plus (g : Permitted h x y) (q : Permitted h z y) :
    digit h (plus y x z) y = digit h x y + digit h z y := by
  have v : (1-plus y x z*y)*(inv x y*inv z y)=1 := by
    rw [mul_comm (plus _ _ _),plus_mul,mul_comm y x,mul_comm y z,mul_mul_mul_comm,
      g.unit,q.unit,one_mul]
  apply ext (h:=h)
  rw [read (g.addition q) v,Symbols.first g.unit q.unit,neg_add,encode_add,Subgroup.coe_mul,
    read g g.unit,read q q.unit]

theorem digit_difference (g : Permitted h x y) (q : Permitted h z y) :
    digit h z y - digit h x y = digit h (inv x y * (z-x)) y := by
  have t := digit_plus g ((g.diff q).mul (inv x y))
  have e : plus y x (inv x y * (z-x))=z := by
    unfold plus
    rw [mul_comm y x, mul_comm (inv _ _ * _),← mul_assoc,g.unit,one_mul]
    ring
  rw [e] at t
  rw [t,add_sub_cancel_left]

end WilliamsSSE.Paper.Residues
end
