import Paper.ThetaMiddle

/-! # Additivity in a factorization of the modulus, with no coprimality condition -/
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

variable {r s : RingAt k} {U V W : St Z}

theorem relative_product (p : f.coeff 0=1) (q : g.coeff 0=1) (e : u*v=1+a*(f*g))
    (b : reduce k f * r=1) (d : reduce k g * s=1)
    (h : Displays ids U (L u v)) (t : Displays ids V (J f u (a*g) v))
    (l : Displays ids W (J (f*g) u a v)) (hk : 0 < k) :
    (productLift p q e b d h l).relative hk =
      (unitLift p (pair_left e) b U V h t).relative hk *
      (secondLift p q e d t l).relative hk := by
  let z := unitLift p (pair_left e) b U V h t
  have y : (productLift p q e b d h l).raw=z.raw * (secondLift p q e d t l).raw :=
    split_word (balance (reduce k f) r) (balance (reduce k g) s)
      (push (reduce k) U) (push (reduce k) V) (push (reduce k) W)
      (kernel_central z.kernel _)
  rw [Lifts.relative,y,strip_mul _ _ _ z.kernel]
  rfl

theorem product (hn : 0 < N) (p : f.coeff 0=1) (q : g.coeff 0=1) (e : u*v=1+a*(f*g)) :
    theta N (based_mul p q) u=theta N p u+theta N q u := by
  let h := Nat.lt_succ_self N
  obtain ⟨U,t⟩ := (stableL u v) ids
  obtain ⟨V,w⟩ := (unitPair p (pair_left e)).right ids
  obtain ⟨W,l⟩ := (unitPair (based_mul p q) e).right ids
  change Displays ids V (J f u (a*g) v) at w
  change Displays ids W (J (f*g) u a v) at l
  obtain ⟨r,b⟩ := inverse_at ((N+1)+(N+1)) p
  obtain ⟨s,d⟩ := inverse_at ((N+1)+(N+1)) q
  apply (encode_bijective hn).1
  rw [encode_add]
  apply Subtype.ext
  rw [Subgroup.coe_mul,encode_theta hn h _ e (productLift p q e b d t l),
    encode_theta hn h _ (pair_left e) (unitLift p (pair_left e) b U V t w),
    encode_theta hn h _ (pair_right e) (secondLift p q e d w l),
    relative_product p q e b d t w l,map_mul]


end WilliamsSSE.Paper.Theta
end
