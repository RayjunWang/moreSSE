import Paper.ThetaProduct

/-! # The right lift for one factor supplies the left lift for the next -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

theorem based_mul (p : f.coeff 0=1) (q : g.coeff 0=1) : (f*g).coeff 0=1 := by
  simp [coeff_mul,p,q]

theorem pair_right (e : u*v=1+a*(f*g)) : u*v=1+(a*f)*g := by rw [mul_assoc,e]

def middle (p : f.coeff 0=1) (q : g.coeff 0=1) (e : u*v=1+a*(f*g)) :
    Bridge.Pair (diag g) (diag g) (times (Renewal.red g u) ∘ marks g) (marks g) where
  L := J f u (a*g) v
  D := J (f*g) u a v
  eqn := J_split
  det := J_det (pair_left e)
  det' := J_det e
  act := J_action _ _ _ _ _
  left := (unitPair p (pair_left e)).right
  right := (unitPair (based_mul p q) e).right

variable {r s : RingAt k} {U V W : St Z}

def secondLift (p : f.coeff 0=1) (q : g.coeff 0=1) (e : u*v=1+a*(f*g))
    (b : reduce k g * s=1)
    (t : Displays ids V (J f u (a*g) v)) (l : Displays ids W (J (f*g) u a v)) :
    Lifts ids k (diag g) (diag g) (times (Renewal.red g u) ∘ marks g) (marks g) where
  toPair := middle p q e
  u := V
  v := W
  left_lift := t
  right_lift := l
  W := balance (reduce k g) s
  src := balances b
  dst := balances b

def productLift (p : f.coeff 0=1) (q : g.coeff 0=1) (e : u*v=1+a*(f*g))
    (b : reduce k f * r=1) (d : reduce k g * s=1)
    (h : Displays ids U (L u v)) (l : Displays ids W (J (f*g) u a v)) :
    Lifts ids k (diag (f*g)) (diag (f*g))
      (times (Renewal.red (f*g) u) ∘ marks (f*g)) (marks (f*g)) where
  toPair := unitPair (based_mul p q) e
  u := U
  v := W
  left_lift := h
  right_lift := l
  W := balance (reduce k f) r * balance (reduce k g) s
  src := normal_product (balances b) (balances d)
  dst := normal_product (balances b) (balances d)


end WilliamsSSE.Paper.Theta
end
