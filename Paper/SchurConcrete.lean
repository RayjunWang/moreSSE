import Paper.SchurTotal

/-! # Both elimination orders for the explicit signed bipartite matrix -/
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

def xs (n : ℕ) : Fin n → ℕ := Fin.val
def ys (n d : ℕ) (i : Fin d) := i.val+n

def bipartite (N : ℕ) (A : Matrix (Fin n) (Fin d) ℤ) (C : Matrix (Fin d) (Fin n) ℤ) :
    Table (RingAt N) := fun i j =>
  if e : i < n then
    if j < n then (if i=j then 1 else 0)
    else if f : j-n < d then -(A ⟨i,e⟩ ⟨j-n,f⟩ : RingAt N) else 0
  else if v : i-n < d then
    if u : j < n then -(tau N * C ⟨i-n,v⟩ ⟨j,u⟩)
    else (if i=j then 1 else 0)
  else 0

theorem active (N : ℕ) (A : Matrix (Fin n) (Fin d) ℤ) (C : Matrix (Fin d) (Fin n) ℤ) :
    Active 0 (xs n) (ys n d) A C (bipartite N A C) := by
  constructor
  · intro i j _ _
    simp [bipartite,xs,i.isLt,j.isLt,Fin.val_inj]
  · intro i j _
    simp [bipartite,xs,ys,i.isLt,j.isLt]
  · intro i j _
    simp [bipartite,xs,ys,i.isLt,j.isLt]
  intro i j
  simp [bipartite,ys,i.isLt,Fin.val_inj]

theorem disjoint (n d : ℕ) : (List.ofFn (xs n) ++ List.ofFn (ys n d)).Nodup := by
  rw [List.nodup_append,List.nodup_ofFn,List.nodup_ofFn]
  refine ⟨Fin.val_injective,?_,?_⟩
  · intro i j h
    exact Fin.ext (Nat.add_right_cancel h)
  intro x a y b h
  subst y
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp a
  obtain ⟨j,t⟩ := List.mem_ofFn.mp b
  simp only [xs,ys] at t
  omega

theorem extra (n d : ℕ) : n+d ∉ List.ofFn (xs n) ++ List.ofFn (ys n d) := by
  rw [List.mem_append,List.mem_ofFn,List.mem_ofFn]
  rintro (⟨i,t⟩ | ⟨j,t⟩)
  · rw [xs] at t;omega
  rw [ys] at t;omega

def initial (N : ℕ) (A : Matrix (Fin n) (Fin d) ℤ) (C : Matrix (Fin d) (Fin n) ℤ) :=
  lift (n+d) (List.ofFn (ys n d) ++ List.ofFn (xs n)) (bipartite N A C)

def finalWord (N : ℕ) (A : Matrix (Fin n) (Fin d) ℤ) (C : Matrix (Fin d) (Fin n) ℤ) :=
  lift (n+d) (List.ofFn (xs n) ++ List.ofFn (ys n d)) (bipartite N A C)

theorem price_formula (h : 0 < N) (A : Matrix (Fin n) (Fin d) ℤ)
    (C : Matrix (Fin d) (Fin n) ℤ) :
    finalWord N A C * (initial N A C)⁻¹=(encode h (-total h A C)).val := by
  rw [finalWord,initial,rectangular h (active N A C) (disjoint n d) (extra n d),
    mul_inv_cancel_right]

end WilliamsSSE.Paper.SchurLift
end
