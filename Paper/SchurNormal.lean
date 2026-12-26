import Paper.SchurAdmit

/-! # The normalizer in the convention of the restriction theorem -/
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

theorem dot_relation (M : Table (RingAt N)) (nd : l.Nodup) (w : i ∈ l)
    (f : Vec (RingAt N)) :
    dot l (relation M i) f = dot l (M i) f + f i := by
  have z : relation M i=M i+Restriction.single i 1 := by
    funext j
    simp only [relation,Pi.add_apply,Restriction.single,eq_comm (a:=j),add_comm]
  rw [z,dot_add,dot_single nd w,one_mul]

theorem normalizer (g : Clean h l (relation M)) (nd : l.Nodup) (w : k ∉ l) :
    (family _).Rep (ordinary k l M) (normal M l k (inverseDet l (relation M))) := by
  rw [rep_iff]
  intro f
  funext i
  rw [ordinary,action (g.admits nd) nd w,normal]
  by_cases e : i ∈ l
  · rw [if_pos e,if_pos e,dot_relation M nd e]
  rw [if_neg e,if_neg e]

theorem adic (h : 0 < N) (g : ∀ i ∈ l, ∀ j ∈ l, aug h (M i j)=0) :
    Clean h l (relation M) := by
  intro i u j v
  simp [relation,g i u j v,apply_ite]

end WilliamsSSE.Paper.SchurLift
end
