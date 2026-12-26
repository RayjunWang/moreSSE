import Paper.SmallTables

/-! # Reconstructing the nine entries of every return block -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}

def correction (c : PairTable) (n : ℕ) : Matrix Slot Slot ℤ :=
  fromBlocks (Matrix.of fun i j => (c i j).getD n 0)
    (Matrix.of fun i _ => -((c i 0).getD n 0 + (c i 1).getD n 0)) 0 0

def entry (l : List ℕ) (c : PairTable) (n : ℕ) (i j : Slot) : ℤ :=
  (l.map (share j)).getD n 0 - correction c n i j

def blocks (l : List ℕ) (c : PairTable) (n : ℕ) : Matrix Slot Slot ℕ :=
  Matrix.of fun i j => (entry l c n i j).toNat

theorem signed_entry (l : List ℕ) (c : PairTable) (n : ℕ) (i j : Slot) :
    -(presentation (twoRows c) (part l) i j).coeff (n+1) = entry l c n i j := by
  have t : (whole (twoRows c) i j).coeff (n+1) = correction c n i j := by
    rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
      simp [whole,left,lastArm,correction,coeff_add,coeff_sub,coeff_one,twoRows_next]
  simp [presentation,identical,part,coeff_sub,poly_coeff,entry,t]

theorem blank_entry (q : l.length ≤ m+1) (r : ∀ i j, (c i j).length ≤ m+1)
    (w : m < n) (i j : Slot) : entry l c n i j = 0 := by
  have a (i j : Fin 2) : (c i j).getD n 0 = 0 := beyond 0 ((r i j).trans w)
  have b : (l.map (share j)).getD n 0 = 0 := beyond 0 (by rw [List.length_map];exact q.trans w)
  simp only [List.getD] at a
  rw [entry,b,zero_sub,neg_eq_zero]
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;> simp [correction,a]

theorem table (q : l.length ≤ m+1) (r : ∀ i j, (c i j).length ≤ m+1)
    (u : Tagged (twoRows c) a)
    (e : ∀ n : Fin (m+1), ∀ i j, 0 ≤ entry l c n.val i j)
    (b : ∀ i, 0 < blocks l c m i i)
    (h : ∀ n : Fin (m+1), ∀ i, ∑ j, blocks l c n.val i j = weight l (n.val+1)) :
    Data m (weight l) (part l) (blocks l c) (twoRows c) a := by
  refine ⟨u,?_,?_,h,b,table_degree r⟩
  · intro n
    ext i j
    change (((entry l c n i j).toNat : ℕ):ℤ) = -(presentation _ _ i j).coeff (n+1)
    rw [signed_entry,Int.toNat_of_nonneg]
    by_cases z : m < n
    · exact (blank_entry q r z i j).ge
    exact e ⟨n,by omega⟩ i j
  intro n z
  ext i j
  simp [blocks,blank_entry q r z]

def zeroTable : PairTable := Matrix.of fun _ _ => []

theorem zero_V : twoRows zeroTable = 1 := by ext i j; simp [twoRows,poly,sequence,zeroTable]

theorem table_zero {N : ℕ} (h : 0 < N) : Tagged (twoRows zeroTable) (0:SG.Vector N) := by
  rw [zero_V]
  refine ⟨h,1,Saturation.Lift.identity ids _,map_one _,?_⟩
  rw [map_one]
  exact (congrArg Subtype.val (Layers.encode_zero h)).symm

theorem unchanged (l : List ℕ) (n : ℕ) (i j : Slot) :
    blocks l zeroTable n i j = blocks l zeroTable n (.inr ()) j := by
  rcases i with i|⟨⟩ <;> rcases j with j|⟨⟩ <;>
    simp [blocks,entry,correction,zeroTable,List.getD]

theorem initial_split (u : Data m (weight l) (part l) (blocks l zeroTable)
    (twoRows zeroTable) a) (q : l.length ≤ m+1) :
    Subdivision.SSE (front m (blocks l zeroTable)) (scalar m (weight l)) := by
  apply balance u.blank (unchanged l)
  intro n
  by_cases h : n < m+1
  · exact u.weight ⟨n,h⟩ _
  rw [u.blank n (by omega),weight,beyond _ (q.trans (by omega))]
  simp

end WilliamsSSE.Paper.SmallGraphs
end

