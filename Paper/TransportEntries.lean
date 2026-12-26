import Paper.TransportLetter
import Paper.SchurJump

/-! # The bipartite relation and its two rectangular factors -/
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

def constantBlock (N : ℕ) (A : Matrix (Fin m) (Fin d) ℤ) := (-cm A).map (reduce N)
def returnBlock (N : ℕ) (C : Matrix (Fin d) (Fin m) ℤ) := (-lag C).map (reduce N)

theorem scalar (N : ℕ) (x : ℤ) : reduce N (Polynomial.C x)=(x:RingAt N) := by
  have t : Polynomial.C x=(x:Z) := by simp
  rw [t,map_intCast]

theorem constant_val (A : Matrix (Fin m) (Fin d) ℤ) (i : Fin m) (j : Fin d) :
    constantBlock N A i j= -(A i j : RingAt N) := by
  change reduce N (-Polynomial.C (A i j))=_
  rw [map_neg,scalar]

theorem return_val (C : Matrix (Fin d) (Fin m) ℤ) (j : Fin d) (i : Fin m) :
    returnBlock N C j i= -(tau N*C j i) := by
  change reduce N (-(Polynomial.X*Polynomial.C (C j i)))=_
  rw [map_neg,map_mul,scalar]
  rfl

theorem entries_row (u : Apart Y X) (A : Matrix (Fin m) (Fin l) R)
    (i : Fin d) (j : ℕ) : entries e X T A (e (Y i)) j=0 :=
  fill_other _ (fun k w => u i k (e.injective w.symm))

theorem entries_column (u : Apart X Y) (A : Matrix (Fin m) (Fin d) R)
    (i j : Fin m) : entries e X Y A (e (X i)) (e (X j))=0 := by
  change entries e X Y A ((X.trans e) i) (e (X j))=_
  rw [entries,fill_named]
  exact fill_other _ (fun k w => u j k (e.injective w.symm))

def mixed (N : ℕ) (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) :=
  relation (entries e X Y (constantBlock N A) + entries e Y X (returnBlock N C))

theorem mixed_active (N : ℕ) (e : Fin n ↪ ℕ) (u : Apart X Y)
    (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) :
    Active 0 (X.trans e) (Y.trans e) A C (mixed N e X Y A C) := by
  constructor
  · intro i j _ _
    simp [mixed,relation,e.injective.eq_iff,X.injective.eq_iff,entries_row u,
      entries_column u]
  · intro i j _
    simp [mixed,relation,e.injective.eq_iff,u i j,entries_row u,entry,constant_val]
  · intro i j _
    simp [mixed,relation,e.injective.eq_iff,u.symm i j,entries_row u.symm,entry,return_val]
  intro i j
  simp [mixed,relation,e.injective.eq_iff,Y.injective.eq_iff,entries_row u.symm,
    entries_column u.symm]

end WilliamsSSE.Paper.Transport
end
