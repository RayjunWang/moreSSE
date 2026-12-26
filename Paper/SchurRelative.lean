import Paper.SchurSweep
import Paper.SchurConcrete

/-! # The forward column comparison in the original relative-word definition -/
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

def adjacency (M : Table R) : Table R := fun i j => M i j - if i=j then 1 else 0

theorem same_relation (M : Table R) : relation (adjacency M)=M := by
  funext i j
  rw [relation,adjacency,add_sub_cancel]

theorem ordinary_adj (M : Table (RingAt N)) :
    ordinary k l (adjacency M)=lift k l M := by rw [ordinary,same_relation]

theorem from_parity (h : 0 < N) (nd : (l++t).Nodup) (kn : k ∉ l++t)
    (a : Independent M l) (b : Independent M t) (v : SG.Vector N)
    (w : ordinary k (l++t) M=price h v * ordinary k (t++l) M) :
    (family _).relative M l t (ordinary k l (jump M t)) (ordinary k t (jump M l))=
      (encode h v).val := by
  rw [List.mem_append,not_or] at kn
  have nd' : (t++l).Nodup := List.perm_append_comm.nodup_iff.mpr nd
  rw [parity h nd kn.1 a b,parity h nd' kn.2 b a] at w
  rw [Roots.relative_ratio,w,_root_.mul_inv_rev,mul_assoc (_root_.Inv.inv ((family _).parity M l t _)),
    (price_comm h v _).inv_left.eq,inv_mul_cancel_left,← (price_comm _ _ _).inv_left.eq,mul_inv_cancel_right,
    price,encode_neg,Subgroup.coe_inv,inv_inv]

theorem Active.independentX (g : Active 0 X Y A C M) (u : Function.Injective X) :
    Independent (adjacency M) (List.ofFn X) := by
  intro i hi j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
  simp [adjacency,g.xx i j (by omega) (by omega),u.eq_iff]

theorem Active.independentY (g : Active 0 X Y A C M) (u : Function.Injective Y) :
    Independent (adjacency M) (List.ofFn Y) := by
  intro i hi j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
  simp [adjacency,g.yy,u.eq_iff]

theorem relative (h : 0 < N) (g : Active 0 X Y A C M)
    (nd : (List.ofFn X ++ List.ofFn Y).Nodup) (w : k ∉ List.ofFn X ++ List.ofFn Y) :
    (family _).relative (adjacency M) (List.ofFn X) (List.ofFn Y)
      (ordinary k (List.ofFn X) (jump (adjacency M) (List.ofFn Y)))
      (ordinary k (List.ofFn Y) (jump (adjacency M) (List.ofFn X)))=
      (encode h (total h A C)).val := by
  apply from_parity h nd w (g.independentX (List.nodup_ofFn.mp nd.of_append_left))
    (g.independentY (List.nodup_ofFn.mp nd.of_append_right))
  rw [ordinary_adj,ordinary_adj]
  exact rectangular h g nd w

end WilliamsSSE.Paper.SchurLift
end
