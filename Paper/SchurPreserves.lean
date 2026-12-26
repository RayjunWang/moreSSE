import Paper.SchurNormal

/-! # Using the ordered lift as a main-block normalizer -/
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

open Matrix

theorem rows_apply (e : Fin n ↪ ℕ) (u : Admits h (List.ofFn e) M)
    (w : k ∉ List.ofFn e) (f : Vec (RingAt N)) :
    project (lift k (List.ofFn e) M) f ∘ e = cut M e *ᵥ (f ∘ e) := by
  funext i
  have hi : e i ∈ List.ofFn e := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [Function.comp_apply,action u (List.nodup_ofFn.mpr e.injective) w,
    if_pos hi,dot,List.map_ofFn,List.sum_ofFn]
  rfl

theorem preserves (e : Fin n ↪ ℕ) (u : Admits h (List.ofFn e) M)
    (w : k ∉ List.ofFn e) :
    Preserves e (lift k (List.ofFn e) M) (cut M e) := by
  refine ⟨rows_apply e u w,?_⟩
  intro x
  apply fill_eq
  · rw [rows_apply e u w,show fill e x ∘ e = x from funext (fill_named x e)]
  intro i hi
  have t : i ∉ List.ofFn e := fun q => by
    obtain ⟨j,g⟩ := List.mem_ofFn.mp q
    exact hi j g
  rw [action u (List.nodup_ofFn.mpr e.injective) w,if_neg t,fill_other x hi]
  simp

def put (e : Fin n ↪ ℕ) (A : Matrix (Fin n) (Fin n) R) : Table R :=
  fun i j => fill e (fun a => fill e (A a) j) i

theorem put_named (e : Fin n ↪ ℕ) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    put e A (e i) (e j)=A i j := by rw [put,fill_named,fill_named]

theorem on_cut (e : Fin n ↪ ℕ) (A : Matrix (Fin n) (Fin n) R) : cut (put e A) e=A :=
  Matrix.ext (put_named e A)

theorem on_slots (e : Fin n ↪ ℕ) {A : Matrix (Fin n) (Fin n) R} {B : Table R}
    (u : ∀ i j, B (e i) (e j)=A i j) :
    Agree B (put e A) (List.ofFn e) := by
  intro i hi j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
  rw [put_named,u]

end WilliamsSSE.Paper.SchurLift
end
