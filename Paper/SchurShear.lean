import Paper.TriangleReward

/-! # Collecting two successive column and row shears -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}

/-- The two outside row or column parameters after eliminating the second pivot. -/
def combine (f g : Vec R) (b : R) : Vec R := fun i => f i-g i*b

theorem cols (X : Roots R (St R)) (hp : p ∉ l) (hq : q ∉ l) (qp : q ≠ p)
    (f g : Vec R) :
    X.col p f (q::l)*X.col q g l =
      X.col p (combine f g (f q)) l * X.col q g l * X.x q p (f q) := by
  rw [Roots.col,(X.col_apart hp hp qp qp (f q) f).eq,mul_assoc,
    X.col_action hp hq qp,← mul_assoc,X.col_add hp]
  unfold combine
  simp only [sub_eq_add_neg,mul_assoc]

theorem rows (hp : p ∉ l) (hq : q ∉ l) (qp : q ≠ p) (f g : Vec R) :
    (family R).row q g l * (family R).row p f (q::l) =
      root p q (f q) * ((family R).row q g l * (family R).row p (combine f g (f q)) l) := by
  have w := congrArg Inv.inv (cols (family R).dual hp hq qp f g)
  rw [mul_inv_rev,mul_inv_rev,mul_inv_rev] at w
  have z : ((family R).dual.x q p (f q))⁻¹=root p q (f q) := by
    change (root p q (-f q))⁻¹=_
    rw [rneg qp.symm,inv_inv]
  rw [z] at w
  exact w

theorem row_swap (hp : p ∉ l) (hq : q ∉ l) (f g : Vec R) :
    Commute ((family R).row p f l) ((family R).row q g l) :=
  (((family R).dual.cols hp hq f g).inv_left).inv_right

theorem outside (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k)
    (hp : p ∉ l) (hk : k ∉ l) (hq : q ∉ l) (x y : R) (f : Vec R) :
    Commute (H p k x y) ((family R).row q f l) := by
  apply Commute.inv_right
  apply Roots.col_comm
  intro i hi
  have ip : i ≠ p := fun e => hp (e ▸ hi)
  have ik : i ≠ k := fun e => hk (e ▸ hi)
  have qi : q ≠ i := fun e => hq (e ▸ hi)
  change Commute (H p k x y) (root q i (-f i))
  have t (a b : R) : Commute (swap p k a b) (root q i (-f i)) := by
    have w : Commute (root p k a) (root q i (-f i)) :=
      (family R).apart pk qi ip.symm qk.symm _ _
    have z : Commute (root k p (-b)) (root q i (-f i)) :=
      (family R).apart pk.symm qi ik.symm pq _ _
    exact (w.mul_left z).mul_left w
  exact (t x y).mul_left (t _ _)

end WilliamsSSE.Paper.SchurLift
end
