import Paper.SignalCost

/-! # A finite threshold circuit built from two-input gates -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
variable [Fintype J] (v : J → X → Bool)

def count (s : Finset J) (x : X) := (s.filter (fun i => v i x = true)).card
abbrev Level (J : Type) [Fintype J] := Fin (Fintype.card J + 2)
def passed (s : Finset J) (l : Level J) : Wire X := fun x => decide (l.val ≤ count v s x)
def layer (s : Finset J) := ⋃ l, single (passed v s l)

theorem vote_recurrence {s : Finset J} {j : J} (h : j ∉ s) (l : Level J) :
    passed v (insert j s) l =
      fun x => passed v s l x || (v j x && passed v s ⟨l.val-1,by have := l.isLt;omega⟩ x) := by
  funext x
  have hn (x : X) : j ∉ s.filter (fun i => v i x = true) := fun e => h (mem_filter.mp e).1
  apply Bool.eq_iff_iff.mpr
  simp only [passed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [count,filter_insert]
  by_cases p : v j x = true
  · rw [if_pos p,card_insert_of_notMem (hn x)]
    rw [and_iff_right p]
    omega
  rw [if_neg p]
  rw [or_iff_left (fun w => p w.1)]

theorem vote_layer (p : ∀ i, Builds S (single (v i)) c) (s : Finset J) :
    Builds S (layer v s) (s.card * (Fintype.card (Level J) * (c+2))) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_,_,.start,Nat.zero_le _,?_⟩
    intro w hw
    obtain ⟨l,rfl⟩ := Set.mem_iUnion.mp hw
    exact .inr ⟨decide (l.val ≤ 0),by funext x; simp [passed,count]⟩
  | @insert j s h ih =>
    rw [card_insert_of_notMem h,Nat.add_mul,Nat.one_mul]
    refine (ih.continueWith ?_).out Set.subset_union_right
    unfold layer
    apply Builds.all
    intro l
    have q (a : Level J) : Builds (S ∪ layer v s) (single (passed v s a)) 0 :=
      Builds.given (Set.singleton_subset_iff.mpr (.inr (Set.mem_iUnion.mpr ⟨a,rfl⟩)))
    have k := (p j).weaken (Set.subset_union_left (s:=S) (t:=layer v s))
    rw [vote_recurrence v h]
    have g := Builds.gate (· || ·) (q l) (Builds.gate (· && ·) k
      (q ⟨l.val-1,by have := l.isLt;omega⟩))
    rw [zero_add] at g
    exact g

def voteCost (m c : ℕ) := m * ((m+2)*(c+2))

theorem threshold (p : ∀ i, Builds S (single (v i)) c) (j : ℕ) (h : j ≤ Fintype.card J + 1) :
    Builds S (single fun x => decide (j ≤ count v univ x)) (voteCost (Fintype.card J) c) := by
  have k := vote_layer v p univ
  rw [card_univ,show Fintype.card (Level J) = Fintype.card J+2 from Fintype.card_fin _] at k
  exact k.out (Set.singleton_subset_iff.mpr (Set.mem_iUnion.mpr ⟨⟨j,by omega⟩,rfl⟩))

end SSEID.Hill
end
