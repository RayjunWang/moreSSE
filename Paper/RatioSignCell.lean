import Paper.RatioSignDelay

/-! # Testing a prescribed sign on every matched phase -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.RatioSign
open Matrix Williams Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {V : Matrix J I ℤ}
  {m n d u v q k l : ℕ}
variable {P : Type} [PartialOrder P] [DecidableEq P] {r : I → P} {s : J → P}
  {A : Matrix I I ℕ} {B : Matrix J J ℕ}

omit [DecidableEq P] in
theorem balance (hc : Good C) (hd : Good D) (a : Recurrent C) (b : Recurrent D)
    (e : Fintype.card I ≤ n) (f : Fintype.card J ≤ n)
    (v : Linear.Height C d) (w : Linear.Height D d)
    (g : Filled r r (C^Linear.period n)) (l : Filled s s (D^Linear.period n)) (p : P) :
    Balanced (part r r p (C^Linear.period n)) (part s s p (D^Linear.period n))
      ((ratio n d * ratio n d : ℕ):ℤ) := by
  intro i i' k y j j'
  have a₁ := column hc a e v i.val i'.val k.val
    (g.pos _ _ (le_of_eq (i'.property.trans i.property.symm)))
  have a₂ := row hd b f w j.val j'.val y.val
    (l.pos _ _ (le_of_eq (j.property.trans j'.property.symm)))
  have c := mul_le_mul a₁ a₂ (hd.pow _ _ _) (mul_nonneg (Int.natCast_nonneg _) (hc.pow _ _ _))
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact c

def delay (n d u : ℕ) := (u+u+1)*(ratio n d * ratio n d)^2

theorem cells (hc : Good C) (hd : Good D) (a : Recurrent C) (b : Recurrent D)
    (e : Fintype.card I ≤ n) (f : Fintype.card J ≤ n)
    (v : Linear.Height C d) (w : Linear.Height D d)
    (hr : Function.Surjective r) (hs : Function.Surjective s)
    (g : Filled r r (C^Linear.period n)) (l : Filled s s (D^Linear.period n))
    (t : Signed (C^Linear.period n) (D^Linear.period n) Z V m)
    (z : Allowed r s Z) (y : Allowed s r V)
    (hm : Linear.Height (mag Z * mag (V * (C ^ Linear.period n)^2)) (2^u)) :
    AllPlus r s (C^Linear.period n) Z ↔
      ∀ i j, r i = s j →
        0 < ((C^Linear.period n)^(delay n d u + delay n d u) * Z) i j := by
  have h (p : P) : Plus (part r r p (C^Linear.period n)) (part r s p Z) ↔
      Bright (part r s p ((C^Linear.period n)^(delay n d u + delay n d u) * Z)) := by
    have := part_nonempty hr p
    have := part_nonempty hs p
    rw [part_mul p (g.supp.pow _) z,part_pow _ g.supp]
    refine criterion (g.part_bright p) (l.part_bright p)
      (t.restrict g.supp l.supp z y p) (Nat.mul_pos (ratio_pos _ _) (ratio_pos _ _))
      (balance hc hd a b e f v w g l p) (u:=u) ?_
    rw [← part_pow _ g.supp,← part_mul _ y (g.supp.pow _),← part_mag,← part_mag,
      ← part_mul p z.mag' (y.mul (g.supp.pow _)).mag']
    exact fun i j => hm i.val j.val
  refine ⟨fun e i j eq => (h _).mp (e (r i)) ⟨i,rfl⟩ ⟨j,eq.symm⟩, fun u p => (h _).mpr ?_⟩
  exact fun i j => u i.val j.val (i.property.trans j.property.symm)

end WilliamsSSE.Paper.RatioSign
