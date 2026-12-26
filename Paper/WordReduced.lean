import Paper.WordOuter

/-! # Enumeration that branches exclusively on nonzero outer terms -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


def reducedAt : (k : ℕ) → {m n : ℕ} → Mat m m → Mat n n → Finset (Pair m n)
  | 0, _, _, A, B => initial A B
  | k+1, m, _, A, B =>
    univ.biUnion fun x : Choice m (mass A) =>
      let P := read x.2.1
      let Q := read x.2.2
      if P*Q = A ∧ Proper P Q then (reducedAt k (Q*P) B).image (attach P Q) else ∅

theorem reduced_succ {y : Pair m n} :
    y ∈ reducedAt (k+1) A B ↔
    ∃ x : Choice m (mass A), (read x.2.1 * read x.2.2 = A ∧
      Proper (read x.2.1) (read x.2.2)) ∧
      ∃ z ∈ reducedAt k (read x.2.2 * read x.2.1) B,
        attach (read x.2.1) (read x.2.2) z = y := by
  simp only [reducedAt,mem_biUnion,mem_univ,true_and]
  apply exists_congr
  intro x
  split <;> simp_all only [mem_image,notMem_empty,false_and,true_and]

theorem reduced_sound {y : Pair m n} (h : y ∈ reducedAt k A B) :
    Reduced A B k y.1 y.2 := by
  induction k generalizing m with
  | zero =>
    obtain ⟨P,Q⟩ := y
    have p : Products A B 0 P Q := initial_mem.mp h
    cases p
    exact .nil _
  | succ k ih =>
    obtain ⟨x,⟨e,p⟩,z,hz,rfl⟩ := reduced_succ.mp h
    exact Reduced.head p (ih hz) e rfl

theorem reduced_complete (h : Reduced A B k P Q) : (P,Q) ∈ reducedAt k A B := by
  induction h with
  | nil => exact initial_mem.mpr (.nil _)
  | cons R S b _ ih =>
    obtain ⟨q,c,d⟩ := b.bounds
    exact reduced_succ.mpr
      ⟨⟨⟨_,Nat.lt_succ_of_le q⟩,enter R c,enter S d⟩,⟨rfl,b⟩,_,ih,rfl⟩

end WilliamsSSE.Paper.Words
end
