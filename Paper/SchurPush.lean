import Paper.SchurPreserves

/-! # Pushing the ordered lift through truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots
open Williams.Congruence
variable {n d m : ℕ}

def image {S : Type} [CommRing S] (f : R →+* S) (M : Table R) : Table S :=
  fun i j => f (M i j)

theorem recover (u : m ≤ N) (w : aug h (M p p)=1) (v : 0 < m) :
    downgrade u (recip (M p p))=recip (image (downgrade u) M p p) := by
  have g : aug v (downgrade u (M p p))=1 :=
    (DFunLike.congr_fun (aug_downgrade u v h) (M p p)).trans w
  apply reverse_unique _ (reciprocal g)
  rw [← map_mul,reciprocal w,map_one]

theorem down_elim (u : m ≤ N) (w : aug h (M p p)=1) (v : 0 < m) :
    image (downgrade u) (eliminate M p)=eliminate (image (downgrade u) M) p := by
  funext i j
  rw [image,eliminate,left,map_sub,map_mul,map_mul,recover u w v]
  rfl

theorem pushH {S : Type} [CommRing S] (f : R →+* S) (p k : ℕ) (x y : R) :
    push f (H p k x y) = H p k (f x) (f y) := by
  simp only [H,swap,map_mul,push_root,map_neg,map_one]

theorem push_diag (u : m ≤ N) (w : aug h (M p p)=1) (v : 0 < m) :
    push (downgrade u) (diagWord M p k)=diagWord (image (downgrade u) M) p k := by
  rw [diagWord,pushH,recover u w v];rfl

theorem push_left (u : m ≤ N) (w : aug h (M p p)=1) (v : 0 < m) :
    push (downgrade u) ((family _).col p (left M p) l) =
      (family _).col p (left (image (downgrade u) M) p) l := by
  rw [push_col _ _ (family _) (fun i j x => push_root _ i j x)]
  apply Roots.col_congr
  intro i _
  rw [Function.comp_apply,left,map_mul,recover u w v];rfl

theorem push_right (u : m ≤ N) (w : aug h (M p p)=1) (v : 0 < m) :
    push (downgrade u) ((family _).row p (right M p) l) =
      (family _).row p (right (image (downgrade u) M) p) l := by
  have z (i j : ℕ) (x : RingAt N) :
      push (downgrade u) ((family _).dual.x i j x) =
        (family _).dual.x i j (downgrade u x) := by
    change push _ (root j i (-x))=root j i (-downgrade u x)
    rw [push_root,map_neg]
  rw [Roots.row,Roots.row,map_inv,push_col _ _ _ z]
  apply congrArg Inv.inv
  apply Roots.col_congr
  intro i _
  rw [Function.comp_apply,right,map_mul,recover u w v];rfl

theorem push_lift (u : m ≤ N) (w : Admits h l M) (v : 0 < m) :
    push (downgrade u) (lift k l M)=lift k l (image (downgrade u) M) := by
  induction l generalizing M with
  | nil => rw [lift,lift,map_one]
  | cons p l ih =>
    rw [Admits] at w
    rw [lift,lift,map_mul,map_mul,map_mul,push_left u w.1 v,push_right u w.1 v,
      push_diag u w.1 v,ih w.2,down_elim u w.1 v]

end WilliamsSSE.Paper.SchurLift
end
