import Paper.Coordinates

/-!
# Sign of a cycle

A direct identity of words. This works over any commutative ring.
The conjugating word is a single upper shear followed by a signed swap.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Symbols
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer

variable {R : Type*} [CommRing R] {a b r : R}

private theorem ij : (0:ℕ) ≠ 1 := by decide

def diagonal (f r : R) : St R := swap 0 1 f r * swap 0 1 (-1) (-1)

/-- The inverse supplied as the last argument is the inverse of 1−uv. -/
def ds (u v r : R) : St R :=
  root 1 0 (-(v*r)) * root 0 1 (-u) * root 1 0 v * root 0 1 (u*r) *
    (diagonal (1-u*v) r)⁻¹

theorem up (e : (1-a*b)*r=1) (x : R) :
    MulAut.conj (normalizer a b r)⁻¹ (root 0 1 x) = root 0 1 (x*r) := by
  have h : project (normalizer a b r) (single 0 (x*r)) = single 0 x := by
    funext k
    by_cases f : 0=k
    · subst k
      rw [(pNormal e _).1,single_eq,single_eq,mul_comm x r,← mul_assoc,e,one_mul]
    by_cases g : 2=k
    · subst k
      rw [(pNormal e _).2.1,single_ne (by decide),single_ne (by decide),mul_zero]
    rw [(pNormal e _).2.2 k f g,single_ne f,single_ne f]
  have v : ∀ f, project (normalizer a b r) f 1 * 1 = f 1 := fun f => by
    rw [(pNormal e _).2.2 _ ij (by decide),mul_one]
  have w := sends ij ij h v
  rw [mul_one] at w
  rw [MulAut.conj_apply,inv_inv,mul_assoc,← w,inv_mul_cancel_left]

theorem down (e : (1-a*b)*r=1) (x : R) :
    MulAut.conj (normalizer a b r)⁻¹ (root 1 0 x) = root 1 0 (x*(1-a*b)) := by
  have h : project (normalizer a b r) (single 1 (x*(1-a*b))) = single 1 (x*(1-a*b)) := by
    funext k
    by_cases f : 0=k
    · subst k
      rw [(pNormal e _).1,single_ne ij.symm,mul_zero]
    by_cases g : 2=k
    · subst k
      rw [(pNormal e _).2.1,single_ne (by decide),mul_zero]
    rw [(pNormal e _).2.2 k f g]
  have v : ∀ f, project (normalizer a b r) f 0 * r = f 0 := fun f => by
    rw [(pNormal e _).1,mul_right_comm,e,one_mul]
  have w := sends ij.symm ij.symm h v
  rw [mul_assoc x,e,mul_one] at w
  rw [MulAut.conj_apply,inv_inv,mul_assoc,← w,inv_mul_cancel_left]

theorem swapped (e : (1-a*b)*r=1) :
    MulAut.conj (normalizer a b r)⁻¹ (swap 0 1 1 1) = swap 0 1 r (1-a*b) := by
  simp only [swap,map_mul,up e,down e,one_mul,neg_one_mul]

theorem comparison (e : (1-a*b)*r=1) :
    compareWord a b r =
    root 0 1 (-(a*r)) * diagonal r (1-a*b) * root 1 0 (b*r) * root 0 1 a * root 1 0 (-b) := by
  let w := swap 0 1 (1:R) 1
  have l : (normalizer a b r)⁻¹ * leftWord a b * normalizer a b r =
      root 0 1 (-(a*r)) * swap 0 1 r (1-a*b) * root 0 1 (-(b*r)) := by
    simpa only [inv_inv,MulAut.conj_apply] using
      (show MulAut.conj (normalizer a b r)⁻¹ (leftWord a b) = _ from by
        rw [leftWord,map_mul,map_mul,up e,swapped e,up e,neg_mul,neg_mul])
  have he : (1:R)*1 = 1 := one_mul _
  have m (s : R) : w * root 0 1 (-s) = root 1 0 s * w := by
    simpa only [neg_mul_neg,one_mul,mul_one] using swap_upper ij he (-s)
  have v : rightWord a b = root 1 0 b * root 0 1 (-a) * w := by
    have g := swap_lower ij he a
    rw [one_mul,mul_neg_one] at g
    rw [rightWord,mul_assoc,g,mul_assoc]
  have q : swap 0 1 r (1-a*b) = diagonal r (1-a*b) * w := by
    rw [diagonal,swap_neg,mul_assoc,inv_mul_cancel,mul_one]
  rw [compareWord,l,v,q,← mul_assoc _ _ w,mul_assoc _ w,m,← mul_assoc,
    mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_inv_rev,
    ← rneg ij,neg_neg,← rneg ij.symm,← mul_assoc]

theorem sign (e : (1-a*b)*r=1) : compareWord a b r = (ds b a r)⁻¹ := by
  let w := swap 0 1 (-1:R) (-1)
  have u (s : R) : MulAut.conj w (root 0 1 s) = root 1 0 (-s) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    simpa only [neg_neg,one_mul,mul_neg_one] using swap_upper ij minus_sq s
  have l (s : R) : MulAut.conj w (root 1 0 s) = root 0 1 (-s) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    simpa only [neg_neg,neg_one_mul,mul_one] using swap_lower ij minus_sq s
  have z : MulAut.conj w (diagonal (1-b*a) r) = diagonal r (1-a*b) := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul,diagonal,diagonal,mul_comm b a]
    unfold w
    rw [← mul_assoc,rot_minus ij e,mul_assoc]
  have c : MulAut.conj w (ds b a r)⁻¹ =
      diagonal r (1-a*b) * root 1 0 (b*r) * root 0 1 a * root 1 0 (-b) *
          root 0 1 (-(a*r)) := by
    rw [ds,map_inv,map_mul,map_mul,map_mul,map_mul,map_inv,z,l,u,l,u,
      neg_neg,neg_neg,mul_inv_rev,inv_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev,
      rneg ij.symm (b*r),rneg ij a,inv_inv,inv_inv,← rneg ij.symm,← rneg ij]
    simp only [mul_assoc]
  have q := kernel_central (pCompare e) (root 0 1 (-(a*r)))
  have t := kernel_central (pCompare e) w
  apply (MulAut.conj w).injective
  rw [c,MulAut.conj_apply,← t.eq,mul_inv_cancel_right]
  apply mul_left_cancel (a := root 0 1 (-(a*r)))
  rw [← q.eq,comparison e]
  simp only [mul_assoc]

theorem rotation_symbol (N k : ℕ) (hk : 0 < k) :
    rot N k = (ds (tau N ^ k) (tau N) (geometric (tau N * tau N ^ k) N))⁻¹ := by
  rw [rot,if_neg hk.ne',sign (normal_inv N k)]

end WilliamsSSE.Paper.Symbols
end
