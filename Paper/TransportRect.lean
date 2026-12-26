import Paper.TransportFrame

/-! # The rectangle on disjoint named slots has the stated display -/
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

def entries (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) R) : Table R :=
  fun i j => fill (X.trans e) (fun k => fill (Y.trans e) (A k) j) i

theorem entry (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) R) (i : Fin m) (j : Fin d) :
    entries e X Y A (e (X i)) (e (Y j))=A i j := by
  change entries e X Y A ((X.trans e) i) ((Y.trans e) j)=_
  rw [entries,fill_named,fill_named]

def list (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) := List.ofFn (X.trans e)

theorem hit (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (i : Fin m) :
    e (X i) ∈ list e X := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem leave {i : ℕ} (w : ∀ j, e (X j) ≠ i) : i ∉ list e X := by
  intro z
  obtain ⟨j,g⟩ := List.mem_ofFn.mp z
  exact w j g

theorem Apart.disjoint (g : Apart X Y) (e : Fin n ↪ ℕ) :
    (list e X).Disjoint (list e Y) := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact leave (fun k t => g.symm k j (e.injective t))

def shear (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) R) :=
  (family R).rect (entries e X Y A) (list e X) (list e Y)

theorem shear_eval (e : Fin n ↪ ℕ) (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R)
    (f : Vec R) :
    project (shear e X Y A) f=cross (entries e X Y A) (list e X) (list e Y) f :=
  rep_iff.mp ((family R).rect_rep _ (List.nodup_ofFn.mpr (X.trans e).injective) (g.disjoint e)) f

theorem shear_display (e : Fin n ↪ ℕ) (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    Displays e (shear e X Y A) (1+spread X Y A) := by
  constructor
  · intro f
    funext i
    rw [Function.comp_apply,shear_eval e g,add_mulVec,one_mulVec,Pi.add_apply,
      add_comm,Function.comp_apply,cross]
    by_cases w : ∃ j, X j=i
    · obtain ⟨j,rfl⟩ := w
      rw [if_pos (hit e X j),spread_apply,dot,list,List.map_ofFn,List.sum_ofFn]
      congr 1
      apply sum_congr rfl
      intro k _
      exact congrArg (· * f (e (Y k))) (entry e X Y A j k)
    rw [if_neg (leave (fun j t => w ⟨j,e.injective t⟩)),
      spread_zero _ _ _ (fun j t => w ⟨j,t⟩),zero_add]
  intro i hi f
  rw [shear_eval e g,cross,if_neg (leave (fun j => hi (X j)))]

theorem stable (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    Elementary.StableWord (1+spread X Y A) := fun e => ⟨_,shear_display e g A⟩

end WilliamsSSE.Paper.Transport
end
