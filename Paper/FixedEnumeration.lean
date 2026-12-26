import Paper.ProperSize

/-! # Finite branching by an explicit list of rectangular factors -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k : ℕ}


abbrev Pair (m n : ℕ) := Mat m n × Mat n m
abbrev Entry (m n b : ℕ) := Fin m → Fin n → Fin (b+1)
abbrev Choice (m b : ℕ) := Σ j : Fin (b+1), Entry m j b × Entry j m b

def read (X : Entry m n k) : Mat m n :=
  Matrix.of fun i j => (X i j).val

def enter (P : Mat m n) (h : ∀ i j, P i j ≤ k) : Entry m n k :=
  fun i j => ⟨P i j,Nat.lt_succ_of_le (h i j)⟩

theorem read_enter (P : Mat m n) (h : ∀ i j, P i j ≤ k) : read (enter P h) = P := rfl

def initial (A : Mat m m) (B : Mat n n) : Finset (Pair m n) :=
  if e : m = n then by
    subst n
    exact if A = B then {(1,1)} else ∅
  else ∅

variable {A : Mat m m} {B : Mat n n} {P : Mat m n} {Q : Mat n m}

theorem initial_mem {y : Pair m n} :
    y ∈ initial A B ↔ Products A B 0 y.1 y.2 := by
  constructor
  · intro h
    unfold initial at h
    split at h
    · rename_i e
      subst n
      by_cases h₀ : A=B
      · subst B
        simp at h
        subst y
        exact .nil _
      simp [h₀] at h
    exact (notMem_empty _ h).elim
  · obtain ⟨P,Q⟩ := y
    dsimp
    intro p
    cases p
    simp [initial]

def attach (P : Mat m n) (Q : Mat n m) (a : Pair n r) : Pair m r :=
  (P*a.1,a.2*Q)

def enumerate : (k : ℕ) → {m n : ℕ} → Mat m m → Mat n n → Finset (Pair m n)
  | 0, _, _, A, B => initial A B
  | k+1, m, _, A, B =>
    univ.biUnion fun x : Choice m (mass A) =>
      let P := read x.2.1
      let Q := read x.2.2
      if P*Q = A then (enumerate k (Q*P) B).image (attach P Q) else ∅

theorem enumerate_next {y : Pair m n} :
    y ∈ enumerate (k+1) A B ↔
    ∃ x : Choice m (mass A), read x.2.1 * read x.2.2 = A ∧
      ∃ z ∈ enumerate k (read x.2.2 * read x.2.1) B, attach (read x.2.1) (read x.2.2) z = y := by
  simp only [enumerate,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro x
  split <;> simp_all only [mem_image,notMem_empty,false_and,true_and]

theorem sound {y : Pair m n} (h : y ∈ enumerate k A B) : Products A B k y.1 y.2 := by
  induction k generalizing m with
  | zero => exact initial_mem.mp h
  | succ k ih =>
    obtain ⟨x,e,z,hz,rfl⟩ := enumerate_next.mp h
    have g := Products.cons (read x.2.1) (read x.2.2) (ih hz)
    rw [e] at g
    exact g

theorem complete (h : Reduced A B k P Q) : (P,Q) ∈ enumerate k A B := by
  induction h with
  | nil => exact initial_mem.mpr (.nil _)
  | cons R S b _ ih =>
    obtain ⟨q,c,d⟩ := b.bounds
    exact enumerate_next.mpr ⟨⟨⟨_,Nat.lt_succ_of_le q⟩,enter R c,enter S d⟩,rfl,_,ih,rfl⟩

theorem essential_right (nz : Proper B B) :
    (P,Q) ∈ enumerate k A B ↔ Products A B k P Q :=
  ⟨sound,fun h => complete (h.trim nz)⟩

theorem essential_left (nz : Proper A A) :
    (Q,P) ∈ enumerate k B A ↔ Products A B k P Q :=
  ⟨fun h => ((essential_right nz).mp h).reverse,fun h => (essential_right nz).mpr h.reverse⟩

end WilliamsSSE.Paper.Words
