import Paper.SchurBoard

/-! # The rectangular support and its successive leading complements -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Finset Matrix
variable {n d u v : ℕ} {X : Fin n → ℕ} {Y : Fin d → ℕ}
    {A : Matrix (Fin n) (Fin d) ℤ} {C : Matrix (Fin d) (Fin n) ℤ}

structure Active (u : ℕ) (X : Fin n → ℕ) (Y : Fin d → ℕ)
    (A : Matrix (Fin n) (Fin d) ℤ) (C : Matrix (Fin d) (Fin n) ℤ)
    (M : Table (RingAt N)) : Prop where
  xx (i j : Fin n) : u ≤ i.val → u ≤ j.val → M (X i) (X j) = if i=j then 1 else 0
  xy (i : Fin n) (a : Fin d) : u ≤ i.val → M (X i) (Y a)= -(A i a : RingAt N)
  yx (a : Fin d) (i : Fin n) : u ≤ i.val → M (Y a) (X i)= -(tau N*C a i)
  yy (a b : Fin d) : M (Y a) (Y b) =
    (if a=b then 1 else 0)-tau N *
      ∑ i : Fin n, if i.val < u then (C a i:RingAt N)*A i b else 0

theorem Active.agree (i : Fin n) (g : Active i.val X Y A C M) :
    Matches M (X i) Y (start N A C i) := by
  constructor
  · exact g.yy
  · exact fun k => g.yx k i le_rfl
  · exact fun k => g.xy i k le_rfl
  rw [g.xx i i le_rfl le_rfl,if_pos rfl]
  rfl

theorem Active.next (h : 0 < N) (i : Fin n) (g : Active i.val X Y A C M) :
    Active (i.val+1) X Y A C (eliminate M (X i)) := by
  have gt (j : Fin n) (e : i.val+1 ≤ j.val) : i ≠ j := fun w => by subst j;omega
  constructor
  · intro j k a b
    rw [eliminate,left,g.xx j k (by omega) (by omega),g.xx j i (by omega) le_rfl,
      if_neg (gt _ a).symm,zero_mul,zero_mul,sub_zero]
  · intro j k a
    rw [eliminate,left,g.xx j i (by omega) le_rfl,if_neg (gt _ a).symm,
      zero_mul,zero_mul,sub_zero,g.xy _ _ (by omega)]
  · intro j k a
    rw [eliminate,g.xx i k le_rfl (by omega),if_neg (gt _ a),
      mul_zero,sub_zero,g.yx _ _ (by omega)]
  intro a b
  rw [eliminate,left,g.yy,g.xx i i le_rfl le_rfl,if_pos rfl,recip_one h,
    g.xy _ _ le_rfl,g.yx _ _ le_rfl,head_next (fun j => (C a j:RingAt N)*A j b) i]
  ring

end WilliamsSSE.Paper.SchurLift
end
