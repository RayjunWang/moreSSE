import Paper.SchurAgree

/-! # Compatibility with the retained-part normalizers of the restriction theorem -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

theorem ordinary_step (h : 0 < N) (g : M p p=0) (w : p ∉ l) (pk : p ≠ k) :
    ordinary k (p::l) M =
      (family _).col p (tr M p) l * ordinary k l (hit M p) * (family _).row p (M p) l := by
  obtain ⟨a,b⟩ := trivial_pivot h g
  have x : (family _).col p (left (relation M) p) l=(family _).col p (tr M p) l := by
    apply Roots.col_congr
    intro i hi
    have ip : i ≠ p := fun e => w (e ▸ hi)
    rw [left,b,mul_one,relation,if_neg ip,zero_add]
    rfl
  have y : (family _).row p (right (relation M) p) l=(family _).row p (M p) l := by
    apply congrArg Inv.inv
    apply Roots.col_congr
    intro i hi
    have pi : p ≠ i := fun e => w (e ▸ hi)
    rw [right,b,mul_one,relation,if_neg pi,zero_add]
  have z : diagWord (relation M) p k=1 := by
    rw [diagWord,b,a]
    exact tor_one (R:=RingAt N) pk
  rw [ordinary,lift,x,y,z,one_mul,congruent (first_schur h g w),← mul_assoc]
  rfl

theorem sweep (h : 0 < N) (nd : (l++t).Nodup) (w : k ∉ l)
    (g : Williams.Restriction.Legal M l) :
    ordinary k (l++t) M =
      (family _).sweep M t (ordinary k t (rest M l)) l := by
  induction l generalizing M with
  | nil => rw [Roots.sweep_nil];rfl
  | cons p l ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    rw [List.mem_cons,not_or] at w
    rw [Williams.Restriction.Legal] at g
    rw [List.cons_append,ordinary_step h g.1 nd.1 (Ne.symm w.1),
      ih nd.2 w.2 g.2,rest,Roots.sweep_cons]

theorem parity (h : 0 < N) (nd : (l++t).Nodup) (w : k ∉ l)
    (g : Independent M l) (f : Independent M t) :
    ordinary k (l++t) M = (family _).parity M t l (ordinary k t (jump M l)) := by
  rw [sweep h nd w g.legal,(family _).block g nd,ordinary_congr (g.two_step f)]

end WilliamsSSE.Paper.SchurLift
end
