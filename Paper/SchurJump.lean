import Paper.SchurRelative

/-! # The endpoints of the actual comparison are the literal two products -/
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

theorem Active.xy_off (g : Active 0 X Y A C M)
    (u : (List.ofFn X).Disjoint (List.ofFn Y)) (i : Fin n) (j : Fin d) :
    adjacency M (X i) (Y j)= -(A i j : RingAt N) ∧
    adjacency M (Y j) (X i)= -(tau N * C j i) := by
  have x : X i ≠ Y j := fun e =>
    u (List.mem_ofFn.mpr ⟨i,e⟩) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  simp [adjacency,x,x.symm,g.xy,g.yx]

theorem Active.productX (g : Active 0 X Y A C M)
    (u : (List.ofFn X).Disjoint (List.ofFn Y)) (i j : Fin n) :
    jump (adjacency M) (List.ofFn Y) (X i) (X j) =
      -(tau N * ((A*C) i j:RingAt N)) := by
  rw [jump,List.map_ofFn,List.sum_ofFn,Matrix.mul_apply,Int.cast_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Function.comp_apply,(g.xy_off u i k).1,(g.xy_off u j k).2,Int.cast_mul]
  ring

theorem Active.productY (g : Active 0 X Y A C M)
    (u : (List.ofFn X).Disjoint (List.ofFn Y)) (i j : Fin d) :
    jump (adjacency M) (List.ofFn X) (Y i) (Y j) =
      -(tau N * ((C*A) i j:RingAt N)) := by
  rw [jump,List.map_ofFn,List.sum_ofFn,Matrix.mul_apply,Int.cast_sum,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Function.comp_apply,(g.xy_off u k i).2,(g.xy_off u k j).1,Int.cast_mul]
  ring

end WilliamsSSE.Paper.SchurLift
end
