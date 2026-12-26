import Paper.TransportEntries

/-! # The polynomial step reduces to the rectangular relative word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}

def norm (N k : ℕ) (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n)
    (A : Matrix (Fin m) (Fin m) ℤ) := chart N k (X.trans e) (turn A)

theorem on_product {D : Table (RingAt N)} (A : Matrix (Fin m) (Fin m) ℤ)
    (u : ∀ i j, D (e (X i)) (e (X j))= -(tau N * A i j)) :
    ordinary k (list e X) D=norm N k e X A := by
  apply SchurLift.congruent
  apply on_slots
  intro i j
  rw [relation]
  change (if e (X i)=e (X j) then 1 else 0) + D (e (X i)) (e (X j)) =
    reduce N (turn A i j)
  rw [u,Bridge.turn,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul]
  simp [e.injective.eq_iff,X.injective.eq_iff,Matrix.one_apply,cm,
    apply_ite,tau,sub_eq_add_neg]

theorem reduce_upper {D : Table (RingAt N)} (A : Matrix (Fin m) (Fin d) ℤ)
    (u : ∀ i j, D (e (X i)) (e (Y j))= -(A i j : RingAt N)) :
    (family _).rect D (list e X) (list e Y)=push (reduce N) (upper e X Y A) := by
  rw [upper,map_shear]
  exact rect_eq _ _ _ _ _ fun i j => (u i j).trans (constant_val A i j).symm

theorem reduce_lower {D : Table (RingAt N)} (w : Apart X Y) (C : Matrix (Fin d) (Fin m) ℤ)
    (u : ∀ j i, D (e (Y j)) (e (X i))= -(tau N * C j i)) :
    (family _).rect D (list e Y) (list e X)=(push (reduce N) (lower e X Y C))⁻¹ := by
  rw [lower,← map_inv,← negative w.symm,map_shear]
  exact rect_eq _ _ _ _ _ fun j i => (u j i).trans (return_val C j i).symm

theorem nodup (e : Fin n ↪ ℕ) (u : Apart X Y) :
    (list e X ++ list e Y).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_ofFn.mpr (X.trans e).injective,List.nodup_ofFn.mpr (Y.trans e).injective,?_⟩
  intro i hi j hj eq
  subst j
  exact u.disjoint e hi hj

end WilliamsSSE.Paper.Transport
end
