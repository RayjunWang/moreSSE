import Paper.SecondPrefix

/-! # The level-two Schur scan is linear in all remaining low-degree entries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Second
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Williams.PositiveDelay Williams.StationaryTriangles
open Residues Symbols Layers Scan Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {m n l k : ℕ} {x y : RingAt 2} {A : Matrix (Fin n) (Fin l) ℤ}
  {B : Matrix (Fin l) (Fin n) ℤ} {F : Scan.Board l 2}
variable {i u : Fin n} {j q : Fin l}

theorem vanish (x y : ℤ) (z : RingAt 2) :
    -(eps*(x:RingAt 2))*z*(-(eps*(y:RingAt 2)))=0 := by
  linear_combination (↑x*↑y*z)*eps_sq

theorem update (r s a c : ℤ) :
    (-(r:RingAt 2)-eps*(c:RingAt 2))*recip (1-eps*(a:RingAt 2))*(-(eps*(s:RingAt 2)))=eps*((r*s:ℤ):RingAt 2) := by
  rw [reciprocal_linear]
  push_cast
  linear_combination (↑r*↑s*↑a+↑c*↑s+eps*↑c*↑a*↑s)*eps_sq

theorem Pattern.next (p : Pattern A B i k F) (w : k < l) :
    Pattern A B i (k+1) (Scan.step F ⟨k,w⟩) := by
  let b : Fin l := ⟨k,w⟩
  have off (j : Fin l) (x : k+1 ≤ j.val) :
      F.a j b = -(eps*(partialProduct A B i j b:RingAt 2)) ∧
      F.a b j = -(eps*(partialProduct A B i b j:RingAt 2)) := by
    have t : j ≠ b := fun z => by subst j;exact (Nat.not_succ_le_self k) x
    rw [p.mat j b (by omega) le_rfl,p.mat b j le_rfl (by omega),
      if_neg t,if_neg t.symm,zero_sub,zero_sub]
    exact ⟨rfl,rfl⟩
  have diag := p.mat b b le_rfl le_rfl
  rw [if_pos rfl] at diag
  constructor
  · intro j q x y
    simp only [Scan.step]
    rw [(off j x).1,(off q y).2,vanish,sub_zero,p.mat j q (by omega) (by omega)]
  · intro j x
    simp only [Scan.step]
    rw [(off j x).1,p.col b le_rfl,vanish,sub_zero,p.col j (by omega)]
  · intro j x
    simp only [Scan.step]
    rw [(off j x).2,diag,p.row b le_rfl,update,p.row j (by omega),transit,transit,before_next w,
      Int.cast_add,mul_add,sub_add_eq_sub_sub]
  simp only [Scan.step]
  rw [diag,p.row b le_rfl,p.col b le_rfl,update,p.endpt,returns,returns,before_next w,
    Int.cast_add,mul_add,sub_add_eq_sub_sub]

theorem pattern (A : Matrix (Fin n) (Fin l) ℤ) (B : Matrix (Fin l) (Fin n) ℤ)
    (i : Fin n) (u : k ≤ l) : Pattern A B i k (through (Scan.start 2 A B i) k) := by
  induction k with
  | zero => exact initial A B i
  | succ k ih =>
    rw [through_succ _ u]
    exact (ih (by omega)).next u

end WilliamsSSE.Paper.Second
end
