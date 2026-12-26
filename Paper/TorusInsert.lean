import Paper.TorusSort

/-! # An insertion moves a factor across exactly the shorter lengths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sorting
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R M : Type} [CommRing R] [AddCommMonoid M]

namespace Reading
variable (r : Reading R M) (k : ℕ)

theorem insert (x : Slot) {l : List Slot}
    (xx : x.1 ≠ k) (xt : x.1 ∉ l.map Prod.fst)
    (kt : k ∉ l.map Prod.fst) (s : l.Pairwise byLength) :
    r.term k x * r.word k l = r.out (row r.pair x l) *
      r.word k (List.orderedInsert byLength x l) := by
  induction l with
  | nil => simp [word,row,r.empty]
  | cons y l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at xt kt
    rw [List.pairwise_cons] at s
    rw [List.orderedInsert_cons]
    by_cases e : byLength x y
    · rw [if_pos e,row_zero r.pair x,r.empty,one_mul,r.cons k x]
      intro z h
      rcases List.mem_cons.mp h with rfl|h
      · exact e
      · exact Nat.le_trans e (s.1 z h)
    · rw [if_neg e,r.cons,r.cons,row_cons,charge,if_neg e,r.combine,
        ← mul_assoc,r.cross k xt.1 xx (Ne.symm kt.1)]
      simp only [mul_assoc]
      rw [ih xt.2 kt.2 s.2,← mul_assoc (r.term k y),← (r.central _ _).eq,mul_assoc]

theorem sorting (l : List Slot) (kn : k ∉ l.map Prod.fst)
    (nd : (l.map Prod.fst).Nodup) :
    r.word k l = r.out (cost r.pair l) * r.word k (l.insertionSort byLength) := by
  induction l with
  | nil => simp [cost,r.empty]
  | cons x l ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at kn
    rw [List.map_cons,List.nodup_cons] at nd
    have p := List.perm_insertionSort byLength l
    have e : row r.pair x (l.insertionSort byLength)=row r.pair x l :=
      (p.map (charge r.pair x)).sum_eq
    have w := r.insert k x (Ne.symm kn.1) (mt (p.map Prod.fst).mem_iff.mp nd.1) (mt (p.map Prod.fst).mem_iff.mp kn.2)
      (List.pairwise_insertionSort byLength l)
    rw [e] at w
    rw [r.cons,ih kn.2 nd.2,← mul_assoc,← (r.central _ _).eq,mul_assoc,w,
      List.insertionSort_cons,cost,add_comm,r.combine,mul_assoc]

end Reading

end WilliamsSSE.Paper.Sorting
end
